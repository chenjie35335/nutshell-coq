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
Module RFJointMulOutput.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointMulSignals.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma function : Store.acc 79597%num s=[::division s].
Proof. exact (RFJointMulFun.actual snap (width snap)). Qed.
Lemma accept b:Store.acc 80104%num s=[::b] -> division s=false ->
 Store.acc 79624%num s=[::~~b].
Proof.
 move=> B Div. have W:=ready snap b B.
 have R:size (Store.acc 79638%num s) = 1 by rewrite (path_value snap _ _ _ _ RFJointMulAccept.p79638) T.fit_uint_low size_low.
 have M:size (Store.acc 79637%num s) = 1 by rewrite W.
 rewrite (path_value snap _ _ _ _ RFJointMulSelect.p79624)
  (RFJointMulAccept.actual snap (width snap) R M) /RFJointMulAccept.compute.
 unfold division in Div.
 by rewrite Div W once.
Qed.
Lemma selected b m:Store.acc 80104%num s=[::b] -> Store.acc 79598%num s=[::m] ->
 (b=true -> m=false) -> wants s=true -> Store.acc 79636%num s=[::false].
Proof.
 move=> B M Past /andP[V /negbTE D]. have Q:=accept b B D.
 have I:size (Store.acc 76049%num s) = 1 by rewrite (input snap).
 have R:size (Store.acc 79624%num s) = 1 by rewrite Q.
 have Y:size (Store.acc 79598%num s) = 1 by rewrite M.
 rewrite (RFJointMulSelect.actual snap R I (width snap) Y) /RFJointMulSelect.compute Q (input snap) V M.
 unfold division in D. rewrite D. case:b B Past Q=> [|] _ P _;last reflexivity. by rewrite (P Logic.eq_refl).
Qed.
Theorem stopped b m:Store.acc 80104%num s=[::b] -> Store.acc 79598%num s=[::m] ->
 (b=true -> m=false) -> wants s=true -> Store.acc 80106%num s=[::false] ->
 is_zero (Store.acc 8856%num s)=true.
Proof.
 move=> B M Past Want Done. have Mode:=selected b m B M Past Want.
 have /andP[/andP[/eqP U _] _]:=Want.
 have [_ E]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ node)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in E. cbn [LoFirrtl.type_of_fexpr] in E.
 rewrite (wire snap _ _ div_type) (wire snap _ _ RFJointMulActive.t79627) Mode
   (path_value snap _ _ _ _ RFJointMulActive.p79627) Done in E.
 case Fire:(is_zero _);first reflexivity.
 exfalso. apply (RFJointMulEX.lane snap U Fire). exact E.
Qed.
End Run.
Print Assumptions stopped.
End RFJointMulOutput.
