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
From NutFixed Require Import RFPortJointClockPins RFPortJointPageTypes RFPortJointBits.
From NutFixed Require Import RFPortJointPageFinish RFPortJointTokenTypes RFPortJointTokenCapture.
From NutFixed Require Import RFPortJointTokenInput RFPortJointClockEX RFPortJointHitRegisters TLBExecution PCPortRegisters.
From NutFixed Require Import RFPortJointHitSatp RFPortJointHitPins RFPortJointHitCone
 RFPortJointTokenIdle RFPortJointTokenQuietTypes.
Module RFJointHitStable.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins ActualFlatEdgeView ActualRegisterLane RFJointHitPins.
Lemma t3621:check_wire S.table S.base 3621%num 39.
Proof. vm_compute;reflexivity. Qed.
Lemma t3603:check_wire S.table S.base 3603%num 64.
Proof. vm_compute;reflexivity. Qed.
Lemma t3611:check_wire S.table S.base 3611%num 121.
Proof. vm_compute;reflexivity. Qed.
Lemma t3612:check_wire S.table S.base 3612%num 121.
Proof. vm_compute;reflexivity. Qed.
Lemma t3613:check_wire S.table S.base 3613%num 121.
Proof. vm_compute;reflexivity. Qed.
Lemma t3614:check_wire S.table S.base 3614%num 121.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Section Pair.
Context {choices p0 p1 prev i0 s0 i1 s1}
 (v:edge_view choices p0 prev i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Local Notation snap:=(PCPortRegisters.PCPortRegisters.snap v).
Local Notation next_snap:=(PCPortRegisters.PCPortRegisters.snap w).
Lemma old_miss token:
 Store.acc 3566%num x=[::token] -> Store.acc 3566%num y=[::true] ->
 Store.acc 4936%num y=[::false] -> Store.acc 80196%num x=[::false] ->
 is_zero (Store.acc 1297%num x)=true -> Store.acc 8367%num x=from_nat 3 1 ->
 Store.acc 4936%num x=[::false].
Proof.
 move=> Token New Miss Quiet Warm Unit.
 destruct token;last first.
 { unfold lane_store in Token |- *.
 have Z3622:Store.acc 3622%num x=[::false] by unfold lane_store; rewrite (path_value snap _ _ _ _ RFJointTokenIdle.p3622) Token.
 have T3622:=RFJointTokenQuietTypes.typed snap 3622%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have T5440:=RFJointTokenQuietTypes.typed snap 5440%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z4936:Store.acc 4936%num x=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointTokenIdle.m4936)) Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   unfold lane_store in Z3622. rewrite T3622 T5440 Z3622 in H.
   unfold lane_store. rewrite H. exact (RFJointClockEX.off _). }
 exact Z4936. }
 have [K L]:=locked snap Quiet.
 refine (Logic.eq_trans (RFJointHitCone.held snap next_snap _ _ _ _ _ _ _) Miss).
 - split;first by rewrite (wire snap _ _ RFJointTokenIdle.t3622) (wire next_snap _ _ RFJointTokenIdle.t3622).
   unfold lane_store in Token,New. by rewrite (path_value snap _ _ _ _ RFJointTokenIdle.p3622)
     (path_value next_snap _ _ _ _ RFJointTokenIdle.p3622) Token New.
 - split;first by rewrite (wire snap _ _ t3611) (wire next_snap _ _ t3611).
   symmetry. exact (kept3611 v w L).
 - split;first by rewrite (wire snap _ _ t3603) (wire next_snap _ _ t3603).
   have Eq:=RFJointHitSatp.hold v w Warm Unit. unfold lane_store in Eq.
   by rewrite (satp snap) (satp next_snap) Eq CheckerWiring.fitted_twice.
 - split;first by rewrite (wire snap _ _ t3621) (wire next_snap _ _ t3621).
   symmetry. exact (kept3621 v w K).
 - split;first by rewrite (wire snap _ _ t3612) (wire next_snap _ _ t3612).
   symmetry. exact (kept3612 v w L).
 - split;first by rewrite (wire snap _ _ t3613) (wire next_snap _ _ t3613).
   symmetry. exact (kept3613 v w L).
 - split;first by rewrite (wire snap _ _ t3614) (wire next_snap _ _ t3614).
   symmetry. exact (kept3614 v w L).
Qed.
End Pair.
Print Assumptions old_miss.
End RFJointHitStable.
