#!/usr/bin/env python3
"""Sequential checked segments and exact compact snapshots; no retries."""
import argparse,subprocess,pathlib,json,resource,time,re,hashlib
R=pathlib.Path(__file__).resolve().parents[2];V=R/'verification';T=V/'firrtl2coq'
p=argparse.ArgumentParser();p.add_argument('--start',type=int,default=5);p.add_argument('--consumed',type=int,required=True);p.add_argument('--block',type=int,default=4096);p.add_argument('--stop',type=int,default=1000);p.add_argument('--memory-gib',type=int,default=12);p.add_argument('--timeout',type=int,default=600);a=p.parse_args()
if a.memory_gib<=0 or a.timeout<=0:p.error("memory-gib and timeout must be positive")
out=V/'build'/('finish-witness-'+time.strftime('%Y%m%d-%H%M%S'));out.mkdir(parents=True)
r={'status':'running','memory_gib':a.memory_gib,'timeout_seconds':a.timeout,'coqc_actions':a.consumed,'model_sha256':hashlib.sha256((V/'proof/NutCoreModel.v').read_bytes()).hexdigest(),'stages':[],'full_run_exists_theorem':False};report=out/'report.json'
def save():report.write_text(json.dumps(r,indent=2)+'\n')
def run(name,cmd):
 s={'name':name,'status':'running'};r['stages'].append(s);save();print(name,flush=True);start=time.monotonic()
 with(out/(name+'.log')).open('w')as log:ret=subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT).returncode
 s.update({'status':'passed'if ret==0 else'failed','exit_code':ret,'seconds':time.monotonic()-start});save()
 if ret:r['status']='stopped_after_failure';save();raise SystemExit(ret)
flags=['-w','-all','-Q',str(T/'lib/simplssrlib'),'simplssrlib','-Q',str(T/'lib/nbits'),'nbits','-R',str(T/'src'),'firrtl','-Q',str(V/'proof'),'NutProof']
for index in range(a.start,a.stop+1):
 if r['coqc_actions']>=57590:break
 n=f'{index:03d}';prev=f'{index-1:03d}';count=min(a.block,57590-r['coqc_actions'])
 run('advance'+n,['python3',str(V/'scripts/prove-nutcore-segments.py'),'--start-index',str(index),'--stop-index',str(index),'--chunk-size',str(count),'--consumed',str(r['coqc_actions']),'--memory-gib',str(a.memory_gib),'--timeout',str(a.timeout),'--previous-module','NutCoreSegment'+prev+'Compact','--previous-state','nut_segment_compact_'+prev])
 r['coqc_actions']+=count;save()
 meta=out/('Metadata'+n+'.v');meta.write_text('From Coq Require Import ZArith.\nFrom mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.\nFrom NutProof Require Import IndexedCheckpoints.\nFrom NutProof.checkpoints Require Import NutCoreSegment'+n+'.\nEval lazy in N.of_nat(size(view_known nut_segment_view_'+n+')).\nEval lazy in N.of_nat(size(view_todo nut_segment_view_'+n+')).\n')
 run('metadata'+n,['coqc',*flags,str(meta)])
 vals=[int(x)for x in re.findall(r'=\s*(\d+)%num',(out/('metadata'+n+'.log')).read_text())];assert len(vals)==2,vals
 known,todo=vals;assert todo==57590-r['coqc_actions'],(todo,r)
 run('compact'+n,['python3',str(V/'scripts/compact-nutcore-checkpoint.py'),str(index),'--todo',str(todo),'--known',str(known),'--memory-gib',str(a.memory_gib),'--timeout',str(a.timeout)])
 run('generate-prefix'+n,['python3',str(V/'scripts/extend-nutcore-chain.py'),'--last',str(index)])
 run('check-prefix'+n,['bash','-c','ulimit -s 262144; exec "$@"','prefix','coqc',*flags,str(V/'proof/NutCoreCheckedExecutionPrefix.v')])
 print('checked prefix',r['coqc_actions'],flush=True)
r['status']='selected_segments_finished';save();print(report,flush=True)
