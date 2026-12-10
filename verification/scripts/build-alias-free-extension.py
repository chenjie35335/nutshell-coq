#!/usr/bin/env python3
"""Compile only new files in a prepared source-only alias-free extension."""
import argparse,hashlib,json,os,resource,shlex,shutil,subprocess,sys,time
from pathlib import Path
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--transformation-report',type=Path,required=True);ap.add_argument('--report',type=Path,required=True);ap.add_argument('--jobs',type=int,default=0,help='0: automatic memory-budgeted concurrency');a=ap.parse_args();a.jobs=a.jobs or (os.cpu_count() or 1);t=json.loads(a.transformation_report.read_text());root=Path(t['output_root']);proof=root/'proof';logs=root.parent/'logs';logs.mkdir(exist_ok=True)
 for name in ['coqc','coqdep']:
  tool=shutil.which(name)
  if not tool or not str(Path(tool).resolve()).startswith('/home/chensj/'):raise RuntimeError('Use with-proof-env.sh')
 soft,hard=resource.getrlimit(resource.RLIMIT_STACK);resource.setrlimit(resource.RLIMIT_STACK,(min(256*1024**2,hard) if hard>=0 else 256*1024**2,hard))
 flags=['-Q',str(root/'firrtl2coq/lib/simplssrlib'),'simplssrlib','-Q',str(root/'firrtl2coq/lib/nbits'),'nbits','-R',str(root/'firrtl2coq/src'),'firrtl','-Q',str(proof),'NutProof'];rows={r['source']:r for r in t['files']};pending=set(t['new_sources']);frozen={}
 base=json.loads(Path(t['base_build_report']).read_text())
 for rel,row in rows.items():
  if sha(proof/rel)!=row['after_sha256']:raise RuntimeError('Source changed: '+rel)
  if rel not in pending:
   vo=(proof/rel).with_suffix('.vo');prior=base['modules'][rel]
   if sha(vo)!=prior['vo_sha256']:raise RuntimeError('Reused vo changed: '+rel)
   frozen[rel]={'source':sha(proof/rel),'vo':sha(vo)}
 dep=subprocess.run(['coqdep',*flags,*[str(proof/rel) for rel in sorted(pending)]],cwd=root,text=True,capture_output=True,check=True)
 if any(x in dep.stderr.lower() for x in ['not been found','cannot find','not found']):raise RuntimeError(dep.stderr)
 graph={rel:set() for rel in pending}
 def local(token):
  q=Path(token);q=(root/q).resolve() if not q.is_absolute() else q.resolve()
  return str(q.relative_to(proof).with_suffix('.v')) if q.suffix=='.vo' and q.is_relative_to(proof) else None
 for line in dep.stdout.replace('\\\n',' ').splitlines():
  left,sep,right=line.partition(':')
  if not sep:continue
  target=next((local(x) for x in shlex.split(left) if local(x)),None)
  if target in graph:graph[target]={local(x) for x in shlex.split(right) if local(x) and local(x)!=target}
 done=set(frozen);failed=set();running={};start=time.monotonic();state={'status':'running','claim':'New source-only extension modules only; recursive kernel validation is separate.','transformation_report':str(a.transformation_report.resolve()),'verification_root':str(root),'modules':{},'graph':{k:sorted(v) for k,v in graph.items()},'reused_artifacts':frozen}
 def save():a.report.parent.mkdir(parents=True,exist_ok=True);a.report.write_text(json.dumps(state,indent=2)+'\n')
 save()
 while pending or running:
  changed=True
  while changed:
   changed=False
   for rel in sorted(list(pending)):
    if graph[rel]&failed:failed.add(rel);pending.remove(rel);state['modules'][rel]={'status':'blocked','dependencies':sorted(graph[rel]&failed)};changed=True
  for rel in sorted(x for x in pending if graph[x]<=done)[:max(0,a.jobs-len(running))]:
   logpath=logs/(rel+'.log');log=logpath.open('w');proc=subprocess.Popen([sys.executable,str(Path(__file__).with_name('proof-memory-budget.py')),'--metrics',str(logpath)+'.memory.json','--','coqc','-time','-w','-all',*flags,str(proof/rel)],cwd=root,stdout=log,stderr=subprocess.STDOUT);running[rel]=(proc,log,time.monotonic(),logpath);pending.remove(rel)
  for rel,(proc,log,then,logpath) in list(running.items()):
   rc=proc.poll()
   if rc is None:continue
   log.close();del running[rel];row={'status':'passed' if rc==0 else 'failed','exit_code':rc,'wall_seconds':time.monotonic()-then,'log':str(logpath),'source_sha256':sha(proof/rel),'local_dependencies':{d:sha((proof/d).with_suffix('.vo')) for d in sorted(graph[rel])}}
   metrics=Path(str(logpath)+'.memory.json')
   if metrics.exists():row['memory_metrics']=json.loads(metrics.read_text())
   if rc==75 and row.get('memory_metrics',{}).get('stopped_for_host_memory_pressure'):
    pending.add(rel);row['status']='requeued_memory_pressure';state.setdefault('memory_pressure_retries',[]).append({'module':rel,'attempt':row});save();continue
   if rc==0:done.add(rel);row['vo_sha256']=sha((proof/rel).with_suffix('.vo'))
   else:failed.add(rel)
   state['modules'][rel]=row;save();print(json.dumps({'module':rel,'exit_code':rc}),flush=True)
  if pending and not running and not any(graph[x]<=done or graph[x]&failed for x in pending):raise RuntimeError('Unresolved new dependency graph')
  time.sleep(.2)
 state['changed_reused_artifacts']=[rel for rel,row in frozen.items() if sha(proof/rel)!=row['source'] or sha((proof/rel).with_suffix('.vo'))!=row['vo']];state['wall_seconds']=time.monotonic()-start;state['status']='compile_passed' if not failed and not state['changed_reused_artifacts'] else 'compile_failed';save();return state['status']!='compile_passed'
if __name__=='__main__':raise SystemExit(main())
