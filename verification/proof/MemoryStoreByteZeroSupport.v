From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTMemoryReportWidthOwnerExecution ReferenceMemoryZeroWriteInstruction.
Module MemoryStoreByteZeroSupport.
(* Initial semantic data-format subdomain: each actual active reference write
   observation is an encoded SB whose second source register is x0. It does
   not constrain data values, queue contents, owner identity, or target proof. *)
Definition byte_zero_writes_run choices initial whole:Prop:=
 forall k store,DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole k store ->
 is_zero(Store.acc 8774%num store)=false ->
 ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.sb_pattern(Store.acc 14936%num store) /\
 extract 24 20(Store.acc 14936%num store)=zeros 5.
End MemoryStoreByteZeroSupport.
