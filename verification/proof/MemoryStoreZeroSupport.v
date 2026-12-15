From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTMemoryReportWidthOwnerExecution MemoryZeroStoreInstruction MemoryStoreByteZeroSupport.
Module MemoryStoreZeroSupport.
(* Initial semantic data-format subdomain: each actual active reference write
   observation is an encoded SB/SH/SW/SD whose second source register is x0. It does
   not constrain data values, queue contents, owner identity, or target proof. *)
Definition zero_source_stores_run choices initial whole:Prop:=
 forall k store,DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole k store ->
 is_zero(Store.acc 8774%num store)=false ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num store) /\
 extract 24 20(Store.acc 14936%num store)=zeros 5.
Theorem byte_domain_included choices initial whole:
 MemoryStoreByteZeroSupport.MemoryStoreByteZeroSupport.byte_zero_writes_run choices initial whole ->zero_source_stores_run choices initial whole.
Proof.
 move=>Byte k store Reached Active. have[Pattern Field]:=Byte k store Reached Active.
 split;last exact Field. exact(MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.sb_included _ Pattern).
Qed.
Print Assumptions byte_domain_included.
End MemoryStoreZeroSupport.
