#!/usr/bin/env python3
"""Rebuild both final generated endpoints from committed sources; reuse no .vo."""
import argparse
import hashlib
import json
import resource
import shlex
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = ROOT/'verification/scripts'
TARGETS = ['NutProof.OriginalPCAndGPRNormalNetConditional', 'NutProof.IMMemoryNormalNetRunEndpoints']


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def coq_flags(verification):
    return ['-Q',str(verification/'firrtl2coq/lib/simplssrlib'),'simplssrlib',
            '-Q',str(verification/'firrtl2coq/lib/nbits'),'nbits',
            '-R',str(verification/'firrtl2coq/src'),'firrtl','-Q',str(verification/'proof'),'NutProof']


def repair_includes(verification, transform):
    records = json.loads((ROOT/'verification/patches/final-net-include-alias-repairs.json').read_text())['records']
    # Only two exact previously audited files and intermediate hashes are allowed.
    import importlib.util
    spec = importlib.util.spec_from_file_location('repro_alias_helpers',SCRIPTS/'prepare-alias-free-extension-cached.py')
    helper = importlib.util.module_from_spec(spec);spec.loader.exec_module(helper)
    rows = {row['source']:row for row in transform['files']}
    applied = []
    for record in records:
        rel = record['source']
        if rel not in rows:
            continue
        path = verification/'proof'/rel
        path.write_text(helper.replay_include_aliases(rel,path.read_text(),[record]))
        rows[rel]['after_sha256'] = sha(path)
        applied.append(record)
    transform['include_export_alias_expansion'] = applied
    return transform


def library_graph(verification, proof_sources):
    """Use real coqdep output, including Require-only edges, without prior .vo."""
    library = (verification/'firrtl2coq').resolve()
    flags = coq_flags(verification)
    graph = {}; pending = set(); visited = set()
    def dependencies(paths):
        result = subprocess.run(['coqdep',*flags,*map(str,paths)],cwd=verification,text=True,capture_output=True,check=True)
        if any(token in result.stderr.lower() for token in ('not been found','cannot find','not found')):
            raise RuntimeError(result.stderr)
        rows = []
        for line in result.stdout.replace('\\\n',' ').splitlines():
            left,sep,right = line.partition(':')
            if not sep:
                continue
            def local(token):
                path = Path(token);path = (verification/path).resolve() if not path.is_absolute() else path.resolve()
                return path.with_suffix('.v') if path.suffix in ('.vo','.vos') and path.is_relative_to(library) else None
            targets = [path for token in shlex.split(left) if (path:=local(token)) is not None]
            deps = {path for token in shlex.split(right) if (path:=local(token)) is not None}
            rows.append((targets,deps))
        return rows
    for _,deps in dependencies(proof_sources):
        pending.update(deps)
    while pending-visited:
        batch = sorted(pending-visited);visited.update(batch)
        for path in batch:
            if not path.is_file():
                raise RuntimeError('Missing generic source: '+str(path))
        for targets,deps in dependencies(batch):
            for target in targets:
                graph[str(target.relative_to(library))] = {str(dep.relative_to(library)) for dep in deps if dep != target}
            pending.update(deps)
    remaining = set(graph);done = set();ordered = []
    while remaining:
        ready = sorted(name for name in remaining if graph[name] <= done)
        if not ready:
            raise RuntimeError('Unresolved/cyclic generic coqdep graph: '+repr(sorted(remaining)))
        ordered.extend(ready);done.update(ready);remaining.difference_update(ready)
    return ordered,graph


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output-dir',type=Path,required=True,help='Fresh output only; no existing build directory is an input.')
    parser.add_argument('--jobs',type=int,default=4)
    parser.add_argument('--prepare-only',action='store_true',help='Freeze sources and coqdep graphs; compile nothing.')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    for name in ('coqc','coqdep','coqchk'):
        tool = shutil.which(name)
        if not tool or not str(Path(tool).resolve()).startswith('/home/chensj/'):
            raise RuntimeError('Run build-final-normal-net-endpoints.sh; Coq tools must resolve under /home/chensj/')
    out = args.output_dir.resolve()
    if out.exists():
        raise RuntimeError('Choose a fresh --output-dir; no stale artifacts are reused')
    # Patch verification precedes any source copy or Coq invocation.
    subprocess.run([sys.executable,str(SCRIPTS/'apply-firrtl2coq-proof-semantics.py')],cwd=ROOT,check=True)
    out.mkdir(parents=True)
    library = out/'library'
    library_sources = []
    for folder in ('src','lib/simplssrlib','lib/nbits'):
        for source in sorted((ROOT/'verification/firrtl2coq'/folder).rglob('*.v')):
            rel = source.relative_to(ROOT/'verification/firrtl2coq');dest = library/rel
            dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(source,dest)
            library_sources.append({'source':str(rel),'sha256':sha(dest)})
    verification = out/'verification';transformation = out/'transformation.json'
    subprocess.run([sys.executable,str(SCRIPTS/'prepare-semantic-rebuild.py'),
        '--source-root',str(ROOT/'verification'),'--library-root',str(library),
        '--output-root',str(verification),'--report',str(transformation),*TARGETS],cwd=ROOT,check=True)
    transform = repair_includes(verification,json.loads(transformation.read_text()))
    transformation.write_text(json.dumps(transform,indent=2)+'\n')
    proof_sources = [verification/'proof'/row['source'] for row in transform['files']]
    order,graph = library_graph(verification,proof_sources)
    report = {'status':'source_graphs_prepared_not_compiled','targets':TARGETS,'output_root':str(verification),
        'transformation_report':str(transformation),'proof_source_count':len(proof_sources),
        'generic_coqdep_graph':{name:sorted(deps) for name,deps in graph.items()},'generic_topological_order':order,
        'generic_source_snapshot':library_sources,'proof_vo_reused':False,'generic_vo_reused':False,
        'toolchain':subprocess.check_output(['coqc','--version'],text=True).strip(),
        'memory_gate':'Every coqc runs through proof-memory-budget.py (host75% ceiling); proof scheduler uses the same gate.',
        'kernel_validation':'Separate complete recursive kernel command; build success alone is not acceptance.'}
    plan = out/'rebuild-plan.json';plan.write_text(json.dumps(report,indent=2)+'\n')
    if args.prepare_only:
        print(json.dumps({'status':report['status'],'proof_sources':len(proof_sources),'generic_sources':len(order)}))
        return
    soft,hard = resource.getrlimit(resource.RLIMIT_STACK)
    requested = 256*1024**2
    if hard != resource.RLIM_INFINITY and hard < requested:
        raise RuntimeError('Stack hard limit below256MiB')
    resource.setrlimit(resource.RLIMIT_STACK,(max(soft,requested) if soft != resource.RLIM_INFINITY else soft,hard))
    logs = out/'library-logs';logs.mkdir();compiled = {};start = time.monotonic()
    for rel in order:
        source = library/rel;log = logs/(rel.replace('/','__')+'.log')
        with log.open('w') as stream:
            rc = subprocess.run([sys.executable,str(SCRIPTS/'proof-memory-budget.py'),'--metrics',str(log)+'.memory.json',
                '--','coqc','-time','-w','-all',*coq_flags(verification),str(source)],cwd=verification,stdout=stream,stderr=subprocess.STDOUT).returncode
        compiled[rel]={'exit_code':rc,'source_sha256':sha(source),'vo_sha256':sha(source.with_suffix('.vo')) if rc == 0 else None,'log':str(log)}
        (out/'library-build.json').write_text(json.dumps({'status':'running' if rc == 0 else 'failed','modules':compiled},indent=2)+'\n')
        if rc:
            raise RuntimeError('Generic source build failed: '+rel+'; see '+str(log))
    (out/'library-build.json').write_text(json.dumps({'status':'compile_passed','wall_seconds':time.monotonic()-start,'modules':compiled},indent=2)+'\n')
    subprocess.run([sys.executable,str(SCRIPTS/'build-alias-free-extension.py'),
        '--transformation-report',str(transformation),'--report',str(out/'proof-build.json'),'--jobs',str(args.jobs)],cwd=ROOT,check=True)
    report['status']='compile_passed_kernel_pending';plan.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'status':report['status'],'verification_root':str(verification),'transformation_report':str(transformation)}))


if __name__ == '__main__':
    main()
