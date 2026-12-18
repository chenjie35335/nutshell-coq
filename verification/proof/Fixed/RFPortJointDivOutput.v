From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutFixed Require Import CheckerRows CheckerWiring ForwardNodes DUTAdd64Cone.
From NutProof Require Import ValueFlowCertificates LoExpressionFacts.
From NutFixed Require Import RFPortJointNoAGates.
From NutFixed Require Import RFPortJointEntry.
From NutFixed Require Import RFPortJointMulInput RFPortJointMulArm RFPortJointMulFun
 RFPortJointMulReady RFPortJointMulStart RFPortJointMulActive RFPortJointMulAccept RFPortJointMulSelect RFPortJointMulEX.
From NutFixed Require Import RFPortJointMulSignals.
From NutFixed Require Import RFPortJointDivControl RFPortJointDivSignals.
Module RFJointDivOutput.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointMulSignals RFJointDivSignals.
Lemma p79635:chain S.table S.base regs 1 79635%num 79726%num [::19040].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma accept n:n<5 -> Store.acc 79724%num s=from_nat 3 n -> division s=true ->
 Store.acc 79624%num s=[::n==0].
Proof.
 move=> Bound State Div. have W:=ready_div snap n Bound State.
 have R:size (Store.acc 79638%num s) = 1 by rewrite W.
 have M:size (Store.acc 79637%num s) = 1 by rewrite (path_value snap _ _ _ _ RFJointMulStart.p79637) T.fit_uint_low size_low.
 rewrite (path_value snap _ _ _ _ RFJointMulSelect.p79624)
  (RFJointMulAccept.actual snap (width snap) R M) /RFJointMulAccept.compute.
 unfold division in Div. by rewrite Div W once.
Qed.
Lemma selected n m:n<5 -> Store.acc 79724%num s=from_nat 3 n -> Store.acc 79598%num s=[::m] ->
 (n != 0 -> m=true) -> wants_div s=true -> Store.acc 79636%num s=[::true].
Proof.
 move=> Bound State M Past /andP[V D]. have Q:=accept n Bound State D.
 have I:size (Store.acc 76049%num s) = 1 by rewrite (input snap).
 have R:size (Store.acc 79624%num s) = 1 by rewrite Q.
 have Y:size (Store.acc 79598%num s) = 1 by rewrite M.
 rewrite (RFJointMulSelect.actual snap R I (width snap) Y) /RFJointMulSelect.compute Q (input snap) V M.
 unfold division in D. rewrite D. case Z:(n==0);first reflexivity. by rewrite (Past (negbT Z)).
Qed.
Theorem stopped n m:n<5 -> Store.acc 79724%num s=from_nat 3 n -> Store.acc 79598%num s=[::m] ->
 (n != 0 -> m=true) -> wants_div s=true -> size (Store.acc 79712%num s) = 6 -> n != 4 ->
 is_zero (Store.acc 8856%num s)=true.
Proof.
 move=> Bound State M Past Want Size N. have Mode:=selected n m Bound State M Past Want.
 have /andP[/andP[/eqP U _] _]:=Want.
 have Out:=proj2 (RFJointDivSignals.actual snap n Bound State Size 79726%num (Fuint 1)
   [::n==4] ltac:(right;left;reflexivity)).
 have [_ E]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ node)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in E. cbn [LoFirrtl.type_of_fexpr] in E.
 rewrite (wire snap _ _ div_type) (wire snap _ _ RFJointMulActive.t79627) Mode
   (path_value snap _ _ _ _ p79635) Out (negbTE N) in E.
 case Fire:(is_zero _);first reflexivity.
 exfalso. apply (RFJointMulEX.lane snap U Fire). exact E.
Qed.
End Run.
Print Assumptions stopped.
End RFJointDivOutput.
