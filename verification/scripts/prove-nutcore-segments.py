#!/usr/bin/env python3
"""Compute checked raw checkpoints, preserving the original first-ready order."""
import argparse,hashlib,json,pathlib,resource,subprocess,time
ROOT=pathlib.Path(__file__).resolve().parents[2]; V=ROOT/'verification'; TOOL=V/'firrtl2coq'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def checkpoint(index,count,previous,module):
 n=f'{index:03d}'; return f'''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel NutCoreExecutionWitness FastKeyCertificates FastLoEvaluation FastLoSegments IndexedCheckpoints CheckpointComposition PairedLoSegments NutCoreSegmentSetup NutCoreSegmentCertificates.
From NutProof.checkpoints Require Import {module}.
Definition nut_segment_step_{n} := nut_seg_advance nut_segment_code {count} {previous}.
Definition nut_segment_fast_step_{n} := paired_advance nut_witness_choices FF.Initial [::]
 [::lo_module_0] nut_seg_memories Store.empty nut_seg_child nut_segment_code {count} {previous}.
Lemma nut_segment_fast_step_{n}_correct : nut_segment_fast_step_{n}=nut_segment_step_{n}.
Proof. exact(paired_advance_correct _ _ _ _ _ _ _ _ _ _). Qed.
Time Definition nut_segment_data_{n} := Eval vm_compute in option_map view_of nut_segment_fast_step_{n}.
Lemma nut_segment_data_{n}_correct : option_map view_of nut_segment_fast_step_{n}=nut_segment_data_{n}.
Proof. Time vm_compute. reflexivity. Qed.
Definition nut_segment_view_{n} := match nut_segment_data_{n} with Some v=>v | None=>view_of {previous} end.
Lemma nut_segment_data_{n}_some : nut_segment_data_{n}=Some nut_segment_view_{n}.
Proof. reflexivity. Qed.
Definition nut_segment_original_{n} := option_segment {previous} nut_segment_fast_step_{n}.
Lemma nut_segment_original_{n}_correct : nut_segment_step_{n}=Some nut_segment_original_{n} /\\
 view_of nut_segment_original_{n}=nut_segment_view_{n}.
Proof.
 have Both : nut_segment_fast_step_{n}=Some nut_segment_original_{n} /\\ view_of nut_segment_original_{n}=nut_segment_view_{n}.
 {{ apply successful_view. rewrite nut_segment_data_{n}_correct. exact nut_segment_data_{n}_some. }}
 split; [rewrite -nut_segment_fast_step_{n}_correct; exact(proj1 Both)|exact(proj2 Both)].
Qed.
Definition nut_segment_checkpoint_{n} := rebuild_indexed nut_segment_original_{n}
 nut_segment_view_{n} (proj2 nut_segment_original_{n}_correct).
Definition frozen_store_bst_{n} := indexed_store_bst nut_segment_original_{n} nut_segment_view_{n}
 (proj2 nut_segment_original_{n}_correct).
Definition frozen_types_bst_{n} := indexed_types_bst nut_segment_original_{n} nut_segment_view_{n}
 (proj2 nut_segment_original_{n}_correct).
Definition nut_segment_frozen_{n} := IndexedSegment
 (view_todo nut_segment_view_{n}) (view_known nut_segment_view_{n})
 (key_set(view_known nut_segment_view_{n}))
 (@Store.M.Bst BValueType.t (view_store nut_segment_view_{n}) frozen_store_bst_{n})
 (@VM.Bst fgtyp (view_types nut_segment_view_{n}) frozen_types_bst_{n})
 (view_children nut_segment_view_{n}).
Lemma nut_segment_frozen_{n}_correct : nut_segment_frozen_{n}=nut_segment_checkpoint_{n}.
Proof. reflexivity. Qed.
Opaque frozen_store_bst_{n} frozen_types_bst_{n}.
Lemma nut_segment_frozen_{n}_cache : known_cache_agrees
 (idx_known nut_segment_frozen_{n}) (idx_cache nut_segment_frozen_{n}).
Proof. exact(build_known_cache_correct(view_known nut_segment_view_{n})). Qed.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--start-index',type=int,default=2);p.add_argument('--stop-index',type=int,default=15);p.add_argument('--timeout',type=int,default=600);p.add_argument('--chunk-size',type=int,default=4096);p.add_argument('--consumed',type=int);p.add_argument('--previous-state');p.add_argument('--previous-module');p.add_argument('--memory-gib',type=int,default=12);a=p.parse_args();
 if a.memory_gib<=0 or a.timeout<=0:p.error("memory-gib and timeout must be positive")
 out=V/'build'/('nutcore-segments-'+time.strftime('%Y%m%d-%H%M%S'));out.mkdir(parents=True,exist_ok=False)
 flags=['-time','-w','-all','-Q',str(TOOL/'lib/simplssrlib'),'simplssrlib','-Q',str(TOOL/'lib/nbits'),'nbits','-R',str(TOOL/'src'),'firrtl','-Q',str(V/'proof'),'NutProof']
 r={'status':'running','memory_gib':a.memory_gib,'timeout_seconds':a.timeout,'model_sha256':sha(V/'proof/NutCoreModel.v'),'paired_source_sha256':sha(V/'proof/PairedLoSegments.v'),'segments':[],'kernel_verified_full_run':False}
 def save(): (out/'report.json').write_text(json.dumps(r,indent=2)+'\n')
 def limits(): resource.setrlimit(resource.RLIMIT_AS,(a.memory_gib*1024**3,a.memory_gib*1024**3));resource.setrlimit(resource.RLIMIT_STACK,(256*1024**2,256*1024**2))
 for index in range(a.start_index,a.stop_index+1):
  consumed=(a.consumed if a.consumed is not None else 4224+(a.start_index-2)*a.chunk_size)+(index-a.start_index)*a.chunk_size
  count=min(a.chunk_size,57590-consumed)
  if count<=0:break
  n=f'{index:03d}';prev=f'nut_segment_frozen_{index-1:03d}';module=f'NutCoreSegment{index-1:03d}'+('Frozen' if index==2 else '')
  if index==a.start_index:
   prev=a.previous_state or prev;module=a.previous_module or module
  source=V/'proof/checkpoints'/f'NutCoreSegment{n}.v'
  if source.with_suffix('.vo').exists():raise SystemExit(f'Refusing to recompute existing checkpoint {source}')
  source.write_text(checkpoint(index,count,prev,module));stage={'index':index,'actions':count,'source_sha256':sha(source),'status':'running'};r['segments'].append(stage);save();print(f'start checkpoint {n}: {count} actions; {out}',flush=True)
  start=time.monotonic()
  with (out/f'{n}.log').open('w') as log,(out/f'{n}.time').open('w') as timing:
   ret=subprocess.run(['/usr/bin/time','-v','timeout','-k','5',str(a.timeout),'coqc',*flags,str(source)],stdout=log,stderr=timing,preexec_fn=limits).returncode
  stage.update({'exit_code':ret,'elapsed_seconds':time.monotonic()-start,'status':'passed' if ret==0 else 'failed'})
  if ret==0:stage['vo_sha256']=sha(source.with_suffix('.vo'))
  save();print(f'checkpoint {n}: {stage["status"]}, {stage["elapsed_seconds"]:.2f}s',flush=True)
  if ret: r['status']='stopped_after_failure';save();return ret
 r['status']='selected_checkpoints_compiled';save();print(out/'report.json',flush=True);return 0
if __name__=='__main__':raise SystemExit(main())
