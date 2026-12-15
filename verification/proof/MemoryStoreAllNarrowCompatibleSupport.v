From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTMemoryReportWidthOwnerExecution MemoryZeroStoreInstruction MemoryStoreZeroSupport.
Module MemoryStoreAllNarrowCompatibleSupport.
(* ISA source-value scope: previous SD/zero-register cases, plus SB with a zero byte and arbitrary upper source bits. *)
Definition compatible_store store : Prop :=
 let word:=Store.acc 14936%num store in
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 3 word \/
 (MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern word /\ extract 24 20 word=zeros 5) \/
 (MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 0 word /\ extract 7 0(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num store))=zeros 8) \/
 (MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 1 word /\ extract 15 0(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num store))=zeros 16) \/
 (MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 2 word /\ extract 31 0(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num store))=zeros 32).
Definition compatible_stores_run choices initial whole : Prop :=
 forall k store,DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole k store ->
 is_zero(Store.acc 8774%num store)=false ->compatible_store store.
Theorem zero_domain_included choices initial whole :
 MemoryStoreZeroSupport.MemoryStoreZeroSupport.zero_source_stores_run choices initial whole ->compatible_stores_run choices initial whole.
Proof. move=>Support k store Reached Active. right;left. exact(Support k store Reached Active). Qed.
Print Assumptions zero_domain_included.
End MemoryStoreAllNarrowCompatibleSupport.
