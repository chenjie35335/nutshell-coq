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
From NutFixed Require Import RFPortJointScoreMask RFPortJointScoreSet RFPortJointScoreInputs RFPortJointScoreBits
 RFPortJointScoreClear RFPortJointScoreUpdate.
Module RFJointScoreBitUpdate.
Lemma low_bit width n :nth false (zeros width) n=false.
Proof. elim:width n=> [|w IH] [|n] //=;exact (IH n). Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Section Proofs.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma tag p n:n<32 ->
 nth false (RFJointScoreInputs.value p s) n=
 (~~is_zero (Store.acc (RFJointScoreInputs.enable p) s)&&
 (to_nat (Store.acc (RFJointScoreMask.address p) s)==n)).
Proof.
 move=> N. have [W _]:=RFJointScoreMask.actual snap p.
 unfold RFJointScoreInputs.value,RFJointScoreInputs.a.
 case:(is_zero _);first exact (low_bit _ _).
 exact (RFJointScoreMask.test _ _ W N).
Qed.
Lemma accepted n:0<n -> n<32 ->
 is_zero (Store.acc 8924%num s)=false -> to_nat (Store.acc 8496%num s)=n ->
 nth false (RFJointScoreUpdate.next s) n=true.
Proof.
 move=> P N En Id.
 rewrite /RFJointScoreUpdate.next (RFJointScoreBits.bit _ _ _ _ P N (RFJointScoreInputs.size_value false s)).
 rewrite (tag true n N) /RFJointScoreInputs.enable /RFJointScoreMask.address En Id eqxx.
 by rewrite orbT.
Qed.
Lemma retained n:0<n -> n<32 ->
 to_nat (Store.acc 8419%num s)=n -> ~~is_zero (Store.acc 81261%num s)=true ->
 nth false (Store.acc 81183%num s) n=true ->
 nth false (RFJointScoreUpdate.next s) n=true.
Proof.
 move=> P N Id Valid Before.
 rewrite /RFJointScoreUpdate.next (RFJointScoreBits.bit _ _ _ _ P N (RFJointScoreInputs.size_value false s)).
 rewrite (tag false n N) /RFJointScoreInputs.enable /RFJointScoreMask.address Before.
 case E:(to_nat (Store.acc 8427%num s)==n);last by rewrite andbF.
 subst n. by rewrite (RFJointScoreClear.preserve snap P (eqP E) Valid).
Qed.
End Proofs.
Print Assumptions accepted.
Print Assumptions retained.
End RFJointScoreBitUpdate.
