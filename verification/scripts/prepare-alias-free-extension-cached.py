#!/usr/bin/env python3
"""Extend an isolated alias-expanded tree from source-only targets; never compile."""
import time
import argparse,hashlib,importlib.util,json,re,shlex,shutil,subprocess,sys
from pathlib import Path
spec=importlib.util.spec_from_file_location('alias_prepare',Path(__file__).with_name('prepare-alias-free-memory.py'))
p=importlib.util.module_from_spec(spec);sys.modules[spec.name]=p;spec.loader.exec_module(p)
def sha(path):
 digest=hashlib.sha256()
 with path.open('rb') as stream:
  for chunk in iter(lambda:stream.read(1024*1024),b''):digest.update(chunk)
 return digest.hexdigest()
def validate_reusable_artifacts(existing,modules,isolated):
 """Hash each artifact once, then check every edge against observed digests.

 This is a single validation pass, not a persistent hash cache. Copied files
 must be hashed separately, so changes during copying are still rejected.
 """
 observed={};checks=0;edges=0
 for rel in existing:
  row=modules.get(rel,{})
  if row.get('status') not in ['passed','reused_current_isolated_artifact','verified_baseline_data_prefix_reuse']:raise RuntimeError('Unverified base module: '+rel)
  actual_source=sha(isolated/'proof'/rel);actual_vo=sha((isolated/'proof'/rel).with_suffix('.vo'));checks+=2
  if actual_source!=row['source_sha256'] or actual_vo!=row['vo_sha256']:raise RuntimeError('Base artifact changed: '+rel)
  observed[rel]=actual_vo
 for rel in existing:
  for dep,digest in modules[rel].get('local_dependencies',{}).items():
   if dep not in observed:raise RuntimeError('Base dependency outside verified catalogue: '+dep)
   if observed[dep]!=digest:raise RuntimeError('Base dependency changed: '+dep)
   edges+=1
 return {'vo_sha256':observed,'artifact_sha_checks':checks,'dependency_edges_checked':edges}
def copy_verified_vo(source,destination,expected):
 shutil.copy2(source,destination)
 if sha(destination)!=expected:raise RuntimeError('Copied base artifact changed: '+str(destination))
def replay_include_aliases(rel,text,records):
 """Replay recorded Include-export repairs, retaining both byte-hash gates."""
 allowed={'DUTRFSharedFrameCertificates.v':'DUTRFSharedMetadata.DUTRFSharedMetadata',
          'ReferenceRFSharedFrameCertificates.v':'ReferenceRFSharedMetadata.ReferenceRFSharedMetadata'}
 matching=[r for r in records if r['source']==rel]
 if not matching:return text
 if len(matching)!=1 or rel not in allowed:raise RuntimeError('Unsupported Include alias repair: '+rel)
 row=matching[0]
 aliases={'M':allowed[rel],'I':'IndexedRegisterFrames.IndexedRegisterFrames',
          'R':'LoRFRegisterFacts.LoRFRegisterFacts','C':'LoCircuit.LoCircuit',
          'N':'LoFormalNodeEquations.LoFormalNodeEquations','E':'LoFormalExecutionFacts.LoFormalExecutionFacts'}
 if rel.startswith('DUT'):aliases['P']='ParameterizedRFTransitionCone.ParameterizedRFTransitionCone'
 if row['aliases']!=aliases:raise RuntimeError('Unexpected Include aliases: '+rel)
 if hashlib.sha256(text.encode()).hexdigest()!=row['before_sha256']:raise RuntimeError('Include repair input changed: '+rel)
 before=p.protected_segments(text)
 for alias,target in aliases.items():text=re.sub(r'(?<![\w.])'+alias+r'\.',target+'.',text)
 if p.protected_segments(text)!=before:raise RuntimeError('Include repair changed protected text: '+rel)
 if hashlib.sha256(text.encode()).hexdigest()!=row['after_sha256']:raise RuntimeError('Include repair output changed: '+rel)
 return text
def main():
 started=time.monotonic();cached_existing_hits=set();new_source_coqdep_calls=0
 ap=argparse.ArgumentParser();ap.add_argument('--base-transformation-report',type=Path,required=True);ap.add_argument('--base-build-report',type=Path,required=True);ap.add_argument('--source-root',type=Path,required=True);ap.add_argument('--output-root',type=Path,required=True);ap.add_argument('--report',type=Path,required=True);ap.add_argument('targets',nargs='+');a=ap.parse_args()
 t=json.loads(a.base_transformation_report.read_text());b=json.loads(a.base_build_report.read_text());base=Path(t['baseline_root']);isolated=Path(t['output_root']);source=a.source_root.resolve();out=a.output_root.resolve()
 if out.exists():raise RuntimeError('Output exists; choose a new directory')
 if b['status']!='compile_passed':raise RuntimeError('Base build is not complete')
 tool=shutil.which('coqdep')
 if not tool or not str(Path(tool).resolve()).startswith('/home/chensj/'):raise RuntimeError('Use with-proof-env.sh')
 flags=['-Q',str(base/'firrtl2coq/lib/simplssrlib'),'simplssrlib','-Q',str(base/'firrtl2coq/lib/nbits'),'nbits','-R',str(base/'firrtl2coq/src'),'firrtl','-Q',str(source/'proof'),'NutProof']
 existing={r['source']:r for r in t['files']};texts={};todo=[]
 for target in a.targets:
  if not target.startswith('NutProof.'):raise RuntimeError('Target must start NutProof.')
  todo.append(target[len('NutProof.'):].replace('.','/')+'.v')
 while todo:
  rel=todo.pop()
  if rel in texts:continue
  path=source/'proof'/rel
  if not path.exists():raise RuntimeError('Missing source: '+str(path))
  if rel in existing and sha(path)!=existing[rel]['before_sha256']:raise RuntimeError('Source differs from frozen baseline: '+rel)
  texts[rel]=path.read_text()
  if rel in existing:
   cached_existing_hits.add(rel)
   continue
  new_source_coqdep_calls+=1
  dep=subprocess.run(['coqdep',*flags,str(path)],cwd=source,capture_output=True,text=True)
  if dep.returncode:raise RuntimeError('coqdep failed for '+rel+' (exit '+str(dep.returncode)+'): '+dep.stderr)
  if any(s in dep.stderr.lower() for s in ['not been found','cannot find','not found']):raise RuntimeError(dep.stderr)
  for line in dep.stdout.replace('\\\n',' ').splitlines():
   _,sep,right=line.partition(':')
   if not sep:continue
   for token in shlex.split(right):
    q=Path(token);q=q if q.is_absolute() else source/q;q=q.resolve()
    if q.suffix in ['.vo','.vos'] and q.is_relative_to(source/'proof'):todo.append(str(q.relative_to(source/'proof').with_suffix('.v')))
 # Include the frozen catalogue, because new modules may refer to its exported aliases.
 for rel,row in existing.items():
  path=base/'proof'/rel
  if sha(path)!=row['before_sha256']:raise RuntimeError('Frozen catalogue original source changed: '+rel)
  texts.setdefault(rel,path.read_text())
 files=[p.File(rel,text) for rel,text in texts.items()];gm={};gf={}
 for row in t['baseline_artifacts']:
  path=Path(row['source']);path=path if path.is_absolute() else base/path
  if path.is_relative_to(base/'proof'):continue
  vo=Path(row['vo']);vo=vo if vo.is_absolute() else base/vo
  if sha(path)!=row['source_sha256'] or sha(vo)!=row['vo_sha256']:raise RuntimeError('Generic source/vo dependency changed: '+str(path))
  rel=str(path.relative_to(base));root='firrtl' if rel.startswith('firrtl2coq/src/') else 'nbits' if rel.startswith('firrtl2coq/lib/nbits/') else 'simplssrlib';gf[path.stem]=root+'.'+path.stem
  for m in re.finditer(r'(?m)^Module\s+(?:(?:Type|Import|Export)\s+)?('+p.IDENT+r')\b',p.mask(path.read_text())):gm.setdefault(m[1],set()).add(root+'.'+path.stem+'.'+m[1])
 prep=p.Prepare(files,gm,gf)
 for alias in prep.aliases.values():prep.resolve_alias(alias)
 # Match the full preparation pass before deciding retained aliases.
 for f in files:
  for m in p.REF.finditer(f.mask):
   if not any(x.start<=m.start()<x.end for x in f.aliases):prep.reference(m.group(),f,m.start())
  for start,end,scope,raw,kind in f.imports:
   if kind=='plain':prep.reference(raw,f,start)
 # Replay the two previously audited Include-export repairs for newly reached
 # sources as well as reused ones. Exact input/output hashes make this fail
 # closed if either source or the alias transformation changes.
 include_repairs=list(t.get('include_export_alias_expansion',[]))
 audit_path=Path(__file__).resolve().parents[1]/'reports/alias-free-csr-causal-next-transformation.json'
 audited=json.loads(audit_path.read_text()).get('include_export_alias_expansion',[])
 prepared=[]
 for f in files:
  after,info=prep.transform(f)
  if f.rel in existing:after=replay_include_aliases(f.rel,after,t.get('include_export_alias_expansion',[]))
  else:
   matching=[r for r in audited if r['source']==f.rel]
   if matching:
    after=replay_include_aliases(f.rel,after,matching)
    info['after_sha256']=hashlib.sha256(after.encode()).hexdigest()
    include_repairs.extend(r for r in matching if r not in include_repairs)
  if p.protected_segments(f.text)!=p.protected_segments(after):raise RuntimeError('Protected segment changed: '+f.rel)
  if f.rel in existing and hashlib.sha256(after.encode()).hexdigest()!=existing[f.rel]['after_sha256']:raise RuntimeError('Existing alias expansion changed: '+f.rel)
  if f.rel in existing:info=existing[f.rel]
  prepared.append((f.rel,after,info))
 # Validate *all* reusable artifacts before writing any output.
 artifact_audit=validate_reusable_artifacts(existing,b['modules'],isolated)
 out.mkdir(parents=True);(out/'proof').mkdir();(out/'firrtl2coq').symlink_to(base/'firrtl2coq',target_is_directory=True)
 for rel,after,info in prepared:
  dest=out/'proof'/rel;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_text(after)
  if sha(dest)!=info['after_sha256']:raise RuntimeError('Prepared source copy changed: '+rel)
  if rel not in existing:
   original=out/'original_sources'/rel;original.parent.mkdir(parents=True,exist_ok=True);original.write_text(texts[rel])
   if sha(original)!=info['before_sha256']:raise RuntimeError('Original source snapshot mismatch: '+rel)
  if rel in existing:copy_verified_vo((isolated/'proof'/rel).with_suffix('.vo'),dest.with_suffix('.vo'),artifact_audit['vo_sha256'][rel])
 report={'cached_existing_dependency_boundary_sha_checked':True,'new_source_coqdep_calls':new_source_coqdep_calls,'cached_existing_boundary_hits':sorted(cached_existing_hits),'preparation_wall_seconds':time.monotonic()-started,'uncached_preparation_script_sha256':'7a4faa17236c8a8c254d697c15bbc4404eae996d26e0899d3a962ae5bd59ac26','preparation_script':str(Path(__file__).resolve()),'preparation_script_sha256':sha(Path(__file__)),'all_frozen_catalogue_before_sources_sha_checked':True,'generic_source_vo_sha_checked':True,'status':'source_only_extension_prepared_not_compiled','claim':'Only validated previous isolated proof artifacts reused. New targets require compilation and full recursive kernel. No promotion or cross-version public API equivalence claimed.','baseline_root':str(base),'source_root':str(source),'output_root':str(out),'base_transformation_report':str(a.base_transformation_report.resolve()),'base_build_report':str(a.base_build_report.resolve()),'targets':a.targets,'reused_module_count':len(existing),'new_sources':sorted(set(texts)-set(existing)),'files':[info for _,_,info in prepared],'protected_comments_strings_byte_identical_for_every_file':True,'baseline_artifacts':t['baseline_artifacts'],'retained_aliases':prep.retained}
 report['include_export_alias_expansion']=include_repairs
 report['reused_artifact_sha_checks']=artifact_audit['artifact_sha_checks']
 report['reused_dependency_edges_checked']=artifact_audit['dependency_edges_checked']
 report['copied_reused_artifacts_sha_checked']=True
 report['original_source_snapshot_root']=str(out/'original_sources')
 report['new_include_alias_repair_evidence']=str(audit_path)
 a.report.parent.mkdir(parents=True,exist_ok=True);a.report.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:report[k] for k in ['status','reused_module_count','new_sources']}))
if __name__=='__main__':main()
