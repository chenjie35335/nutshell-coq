From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
From NutProof Require ImmediatePayloadNodeSemantics.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import RFPortJointZeroPath.
From NutFixed Require Import RFPortJointZeroNodes RFPortJointCSRGranted FixedCSRSelect FixedCSRCommon FixedCSRPermit FixedCSRImplemented CSRPortIFURefDenial.
Module RFJointCSRNominal.
Import CSRRead RFJointZeroPath MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Lemma n65837:hit 65837%num (ref 65838%num).
Proof. vm_compute;reflexivity. Qed.
Lemma n65838:hit 65838%num (gate (ref 11610%num) (ref 65840%num) (ref 65839%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65839:hit 65839%num (blank).
Proof. vm_compute;reflexivity. Qed.
Lemma n65840:hit 65840%num (gate (ref 50243%num) (num 1 [::true]) (ref 65841%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65841:hit 65841%num (gate (ref 19553%num) (ref 65843%num) (ref 65842%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65842:hit 65842%num (gate (ref 21887%num) (ref 65848%num) (ref 65847%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65843:hit 65843%num (gate (ref 19631%num) (ref 65845%num) (ref 65844%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65844:hit 65844%num (gate (ref 50249%num) (num 1 [::true]) (ref 65842%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65845:hit 65845%num (gate (ref 19670%num) (ref 65846%num) (ref 65844%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65846:hit 65846%num (gate (ref 19676%num) (ref 65844%num) (num 1 [::true])).
Proof. vm_compute;reflexivity. Qed.
Lemma n65847:hit 65847%num (gate (ref 24051%num) (ref 65853%num) (ref 65852%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65848:hit 65848%num (gate (ref 21965%num) (ref 65850%num) (ref 65849%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65849:hit 65849%num (gate (ref 50255%num) (num 1 [::true]) (ref 65847%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65850:hit 65850%num (gate (ref 22003%num) (ref 65851%num) (ref 65849%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65851:hit 65851%num (gate (ref 22008%num) (ref 65849%num) (num 1 [::true])).
Proof. vm_compute;reflexivity. Qed.
Lemma n65852:hit 65852%num (gate (ref 26247%num) (ref 65857%num) (ref 65856%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65853:hit 65853%num (gate (ref 24129%num) (ref 65855%num) (ref 65854%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65854:hit 65854%num (gate (ref 50260%num) (num 1 [::true]) (ref 65852%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65855:hit 65855%num (gate (ref 24168%num) (ref 65854%num) (num 1 [::true])).
Proof. vm_compute;reflexivity. Qed.
Lemma n65856:hit 65856%num (gate (ref 28418%num) (ref 65862%num) (ref 65861%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65857:hit 65857%num (gate (ref 26329%num) (ref 65859%num) (ref 65858%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65858:hit 65858%num (gate (ref 50266%num) (num 1 [::true]) (ref 65856%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65859:hit 65859%num (gate (ref 26368%num) (ref 65860%num) (ref 65858%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65860:hit 65860%num (gate (ref 26375%num) (ref 65858%num) (num 1 [::true])).
Proof. vm_compute;reflexivity. Qed.
Lemma n65861:hit 65861%num (gate (ref 30588%num) (ref 65867%num) (ref 65866%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65862:hit 65862%num (gate (ref 28500%num) (ref 65864%num) (ref 65863%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65863:hit 65863%num (gate (ref 50272%num) (num 1 [::true]) (ref 65861%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65864:hit 65864%num (gate (ref 28538%num) (ref 65865%num) (ref 65863%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65865:hit 65865%num (gate (ref 28545%num) (ref 65863%num) (num 1 [::true])).
Proof. vm_compute;reflexivity. Qed.
Lemma n65866:hit 65866%num (gate (ref 45115%num) (ref 65871%num) (ref 65870%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65867:hit 65867%num (gate (ref 30666%num) (ref 65869%num) (ref 65868%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65868:hit 65868%num (gate (ref 50277%num) (num 1 [::true]) (ref 65866%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma n65869:hit 65869%num (gate (ref 30706%num) (ref 65868%num) (num 1 [::true])).
Proof. vm_compute;reflexivity. Qed.
Lemma n65870:hit 65870%num (gate (ref 45344%num) (ref 65872%num) (ref 65839%num)).
Proof. vm_compute;reflexivity. Qed.
Definition permitted s:=forall f,is_zero (Store.acc (FixedCSRSelect.FixedCSRSelect.op f) s)=false ->
 is_zero (Store.acc (FixedCSRPermit.FixedCSRPermit.legal f) s)=false.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma low v c a: hit v (gate (ref c) (ref a) (num 1 [::true])) ->
 is_zero (Store.acc c s)=false -> cold s a -> cold s v.
Proof.
 move=> H P A. unfold cold in *. have [_ V]:=read snap _ _ H Logic.eq_refl.
 rewrite V. apply zero_fit. apply mux;first by rewrite T.value_ref.
 by rewrite T.value_ref P.
Qed.
Hypothesis Permit:permitted s.
Lemma clearRW:cold s 65866%num -> cold s 65861%num.
Proof.
 move=> Tail. apply (RFJointZeroPath.chain snap _ _ _ _ n65861);last exact Tail.
 case F:(is_zero (Store.acc 30588%num s));first exact (or_introl F).
 right.
 have [Err Write]:=RFJointCSRGranted.granted snap FixedCSRCommon.FixedCSRCommon.RW
  (Permit FixedCSRCommon.FixedCSRCommon.RW F).
 have Clear:cold s 50277%num by rewrite /cold Err.
 have Valid:is_zero (Store.acc 30706%num s)=false by rewrite Write.
 have Next:=RFJointZeroNodes.high snap _ _ _ n65868 Clear Tail.
 have Found:=low _ _ _ n65869 Valid Next.
 exact (RFJointZeroPath.chain snap _ _ _ _ n65867 (or_intror Found) Next).
Qed.
Lemma clearRS:cold s 65861%num -> cold s 65856%num.
Proof.
 move=> Tail. apply (RFJointZeroPath.chain snap _ _ _ _ n65856);last exact Tail.
 case F:(is_zero (Store.acc 28418%num s));first exact (or_introl F).
 right.
 have [Err Write]:=RFJointCSRGranted.granted snap FixedCSRCommon.FixedCSRCommon.RS
  (Permit FixedCSRCommon.FixedCSRCommon.RS F).
 have Clear:cold s 50272%num by rewrite /cold Err.
 have Valid:is_zero (Store.acc 28545%num s)=false by rewrite Write.
 have Next:=RFJointZeroNodes.high snap _ _ _ n65863 Clear Tail.
 have Found:=low _ _ _ n65865 Valid Next.
 have Go:=RFJointZeroPath.chain snap _ _ _ _ n65864 (or_intror Found) Next.
 exact (RFJointZeroPath.chain snap _ _ _ _ n65862 (or_intror Go) Next).
Qed.
Lemma clearRC:cold s 65856%num -> cold s 65852%num.
Proof.
 move=> Tail. apply (RFJointZeroPath.chain snap _ _ _ _ n65852);last exact Tail.
 case F:(is_zero (Store.acc 26247%num s));first exact (or_introl F).
 right.
 have [Err Write]:=RFJointCSRGranted.granted snap FixedCSRCommon.FixedCSRCommon.RC
  (Permit FixedCSRCommon.FixedCSRCommon.RC F).
 have Clear:cold s 50266%num by rewrite /cold Err.
 have Valid:is_zero (Store.acc 26375%num s)=false by rewrite Write.
 have Next:=RFJointZeroNodes.high snap _ _ _ n65858 Clear Tail.
 have Found:=low _ _ _ n65860 Valid Next.
 have Go:=RFJointZeroPath.chain snap _ _ _ _ n65859 (or_intror Found) Next.
 exact (RFJointZeroPath.chain snap _ _ _ _ n65857 (or_intror Go) Next).
Qed.
Lemma clearRWI:cold s 65852%num -> cold s 65847%num.
Proof.
 move=> Tail. apply (RFJointZeroPath.chain snap _ _ _ _ n65847);last exact Tail.
 case F:(is_zero (Store.acc 24051%num s));first exact (or_introl F).
 right.
 have [Err Write]:=RFJointCSRGranted.granted snap FixedCSRCommon.FixedCSRCommon.RWI
  (Permit FixedCSRCommon.FixedCSRCommon.RWI F).
 have Clear:cold s 50260%num by rewrite /cold Err.
 have Valid:is_zero (Store.acc 24168%num s)=false by rewrite Write.
 have Next:=RFJointZeroNodes.high snap _ _ _ n65854 Clear Tail.
 have Found:=low _ _ _ n65855 Valid Next.
 exact (RFJointZeroPath.chain snap _ _ _ _ n65853 (or_intror Found) Next).
Qed.
Lemma clearRSI:cold s 65847%num -> cold s 65842%num.
Proof.
 move=> Tail. apply (RFJointZeroPath.chain snap _ _ _ _ n65842);last exact Tail.
 case F:(is_zero (Store.acc 21887%num s));first exact (or_introl F).
 right.
 have [Err Write]:=RFJointCSRGranted.granted snap FixedCSRCommon.FixedCSRCommon.RSI
  (Permit FixedCSRCommon.FixedCSRCommon.RSI F).
 have Clear:cold s 50255%num by rewrite /cold Err.
 have Valid:is_zero (Store.acc 22008%num s)=false by rewrite Write.
 have Next:=RFJointZeroNodes.high snap _ _ _ n65849 Clear Tail.
 have Found:=low _ _ _ n65851 Valid Next.
 have Go:=RFJointZeroPath.chain snap _ _ _ _ n65850 (or_intror Found) Next.
 exact (RFJointZeroPath.chain snap _ _ _ _ n65848 (or_intror Go) Next).
Qed.
Lemma clearRCI:cold s 65842%num -> cold s 65841%num.
Proof.
 move=> Tail. apply (RFJointZeroPath.chain snap _ _ _ _ n65841);last exact Tail.
 case F:(is_zero (Store.acc 19553%num s));first exact (or_introl F).
 right.
 have [Err Write]:=RFJointCSRGranted.granted snap FixedCSRCommon.FixedCSRCommon.RCI
  (Permit FixedCSRCommon.FixedCSRCommon.RCI F).
 have Clear:cold s 50249%num by rewrite /cold Err.
 have Valid:is_zero (Store.acc 19676%num s)=false by rewrite Write.
 have Next:=RFJointZeroNodes.high snap _ _ _ n65844 Clear Tail.
 have Found:=low _ _ _ n65846 Valid Next.
 have Go:=RFJointZeroPath.chain snap _ _ _ _ n65845 (or_intror Found) Next.
 exact (RFJointZeroPath.chain snap _ _ _ _ n65843 (or_intror Go) Next).
Qed.
Theorem quiet : cold s 50243%num -> cold s 45115%num -> cold s 45344%num -> cold s 65837%num.
Proof.
 move=> Known A B. have Init:=RFJointZeroPath.base snap _ n65839.
 have Tail:=RFJointZeroPath.chain snap _ _ _ _ n65870 (or_introl B) Init.
 have Base:=RFJointZeroPath.chain snap _ _ _ _ n65866 (or_introl A) Tail.
 have Safe:=clearRCI (clearRSI (clearRWI (clearRC (clearRS (clearRW Base))))).
 have Last:=RFJointZeroNodes.high snap _ _ _ n65840 Known Safe.
 exact (RFJointZeroPath.alias snap _ _ n65837 (RFJointZeroPath.chain snap _ _ _ _ n65838 (or_intror Last) Init)).
Qed.
End Actual.
Print Assumptions quiet.
End RFJointCSRNominal.
