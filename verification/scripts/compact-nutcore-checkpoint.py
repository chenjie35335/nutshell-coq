#!/usr/bin/env python3
"""Recode an existing checked snapshot; does not execute any DUT action."""
import argparse,json,pathlib,subprocess,resource,time,hashlib
ROOT=pathlib.Path(__file__).resolve().parents[2];V=ROOT/'verification';T=V/'firrtl2coq'
def main():
 p=argparse.ArgumentParser();p.add_argument('index',type=int);p.add_argument('--todo',type=int,required=True);p.add_argument('--known',type=int,required=True);p.add_argument('--memory-gib',type=int,default=12);p.add_argument('--timeout',type=int,default=600);a=p.parse_args();
 if a.memory_gib<=0 or a.timeout<=0:p.error("memory-gib and timeout must be positive")
 n=f'{a.index:03d}'
 out=V/'build'/('compact-'+n+'-'+time.strftime('%Y%m%d-%H%M%S'));out.mkdir(parents=True)
 subprocess.run(['python3',str(V/'scripts/project-checkpoint-lists.py'),'--index',str(a.index),'--todo',str(a.todo),'--known',str(a.known)],check=True)
 for suffix in ['Trees','Compact']:
  source=V/'proof/checkpoints'/f'NutCoreSegment{n}{suffix}.v'
  if a.index!=2:source.write_text((V/'proof/checkpoints'/f'NutCoreSegment002{suffix}.v').read_text().replace('002',n))
 flags=['-time','-w','-all','-Q',str(T/'lib/simplssrlib'),'simplssrlib','-Q',str(T/'lib/nbits'),'nbits','-R',str(T/'src'),'firrtl','-Q',str(V/'proof'),'NutProof'];r={'status':'running','memory_gib':a.memory_gib,'timeout_seconds':a.timeout,'index':a.index,'todo':a.todo,'known':a.known,'stages':[]}
 def save():(out/'report.json').write_text(json.dumps(r,indent=2)+'\n')
 def limit():resource.setrlimit(resource.RLIMIT_AS,(a.memory_gib*1024**3,a.memory_gib*1024**3));resource.setrlimit(resource.RLIMIT_STACK,(256*1024**2,256*1024**2))
 for suffix in ['Lists','Trees','Compact']:
  source=V/'proof/checkpoints'/f'NutCoreSegment{n}{suffix}.v';stage={'name':suffix,'status':'running','source_sha256':hashlib.sha256(source.read_bytes()).hexdigest()};r['stages'].append(stage);save();print(f'compact{n} {suffix}',flush=True);start=time.monotonic()
  with(out/(suffix+'.log')).open('w')as log,(out/(suffix+'.time')).open('w')as timing:
   ret=subprocess.run(['/usr/bin/time','-v','timeout','-k','5',str(a.timeout),'coqc',*flags,str(source)],stdout=log,stderr=timing,preexec_fn=limit).returncode
  stage.update({'status':'passed'if ret==0 else'failed','exit_code':ret,'elapsed_seconds':time.monotonic()-start});save()
  if ret:r['status']='failed';save();return ret
 r['status']='coqc_compact_exact_equality_passed';save();print(out/'report.json',flush=True);return 0
if __name__=='__main__':raise SystemExit(main())
