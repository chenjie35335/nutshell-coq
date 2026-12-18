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
Module RFJointZeroPath.
Import CSRRead MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Definition blank:= num 1 [::false].
Definition cold s port:=is_zero (Store.acc port s)=true.
Lemma mux c a b s te:
 (is_zero (C.value c s te)=false -> is_zero (C.value a s te)=true) ->
 (is_zero (C.value c s te)=true -> is_zero (C.value b s te)=true) ->
 is_zero (C.value (@Emux VarOrder.T c a b) s te)=true.
Proof.
 move=> A B. rewrite T.value_mux.
 destruct (L.type_of_fexpr a te);destruct (L.type_of_fexpr b te);try reflexivity;
 case E:(is_zero (C.value c s te));first [apply zero_sext|apply zero_zext];auto.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma chain v c a b:hit v (gate (ref c) (ref a) (ref b)) ->
 (cold s c \/ cold s a) -> cold s b -> cold s v.
Proof.
 move=> H A B. unfold cold in *.
 have [_ V]:=read snap _ _ H Logic.eq_refl. rewrite V. apply zero_fit. apply mux.
 - rewrite !T.value_ref. move=> E. case:A=>[Bad|Good];last exact Good. by rewrite E in Bad.
 - by rewrite T.value_ref.
Qed.
Lemma alias v a:hit v (ref a) -> cold s a -> cold s v.
Proof.
 move=> H A. unfold cold in *.
 have [_ V]:=read snap _ _ H Logic.eq_refl. rewrite V T.value_ref. exact (zero_fit _ _ A).
Qed.
Lemma base v:hit v blank -> cold s v.
Proof.
 move=> H. unfold cold. have [_ V]:=read snap _ _ H Logic.eq_refl. rewrite V. reflexivity.
Qed.
End Actual.
Print Assumptions chain.
End RFJointZeroPath.
