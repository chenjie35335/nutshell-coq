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
From NutFixed Require Import RFPortJointWalkPermission RFPortJointWalkMode RFPortJointWalkCmdPins.
Module RFJointWalkSnapshot.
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
Lemma t3598:check_wire S.table S.base 3598%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t3599:check_wire S.table S.base 3599%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t3600:check_wire S.table S.base 3600%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t3601:check_wire S.table S.base 3601%num 2.
Proof. vm_compute;reflexivity. Qed.
Lemma t3619:check_wire S.table S.base 3619%num 4.
Proof. vm_compute;reflexivity. Qed.
Lemma t1765:check_wire S.table S.base 1765%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma m64:check_node dictionary lo_module_0_stmt_101700.
Proof. vm_compute;reflexivity. Qed.
Lemma p3598:chain S.table S.base regs 1 3598%num 64%num [::99339;102847].
Proof. vm_compute;reflexivity. Qed.
Lemma p1765:chain S.table S.base regs 1 1765%num 80183%num [::93920;23220;18543].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Lemma amo {choices phase states state te} (snap:S.snapshot choices phase states state te):
 Store.acc 80183%num (C.current_values state)=[::false] ->
 Store.acc 3598%num (C.current_values state)=[::false].
Proof.
 move=> Off.
 have [_ V]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m64)) Logic.eq_refl.
 rewrite T.value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (wire snap _ _ t1765) (path_value snap _ _ _ _ p1765) Off in V.
 by rewrite (path_value snap _ _ _ _ p3598) V.
Qed.
Section Pair.
Context {choices p0 p1 prev i0 s0 i1 s1}
 (v:edge_view choices p0 prev i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Local Notation snap:=(PCPortRegisters.PCPortRegisters.snap v).
Local Notation next_snap:=(PCPortRegisters.PCPortRegisters.snap w).

Theorem held:
 Store.acc 3566%num x=[::true] -> Store.acc 3566%num y=[::true] ->
 Store.acc 80196%num x=[::false] ->
 is_zero (Store.acc 1297%num x)=true -> Store.acc 8367%num x=from_nat 3 1 ->
 Store.acc 80183%num x=[::false] -> Store.acc 80183%num y=[::false] ->
 Store.acc 76599%num y=C.fit (Fuint 64) (Store.acc 76599%num x) ->
 Store.acc 76658%num y=C.fit (Fuint 2) (Store.acc 76658%num x) ->
 Store.acc 4936%num x=[::true] ->
 Store.acc 5280%num x=Store.acc 5280%num y /\ Store.acc 5249%num x=Store.acc 5249%num y.
Proof.
 move=> Token New Quiet Warm Unit AX AY Status Mode Hit.
 have [MX [SU Eff]]:=RFJointWalkMode.stable snap next_snap Status Mode.
 have [K L]:=locked snap Quiet.
 refine (RFJointWalkPermission.held snap next_snap Hit _ _ _ _ _ _ _ _ _ _ _ _).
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
 - split;first by rewrite (wire snap _ _ t3601) (wire next_snap _ _ t3601).
   exact Eff.
 - split;first by rewrite (wire snap _ _ t3600) (wire next_snap _ _ t3600).
   exact SU.
 - split;first by rewrite (wire snap _ _ t3599) (wire next_snap _ _ t3599).
   exact MX.
 - split;first by rewrite (wire snap _ _ t3619) (wire next_snap _ _ t3619).
   symmetry. exact (RFJointWalkCmdPins.kept3619 v w K).
 - split;first by rewrite (wire snap _ _ t3598) (wire next_snap _ _ t3598).
   by rewrite (amo snap AX) (amo next_snap AY).
Qed.
End Pair.
Print Assumptions held.
End RFJointWalkSnapshot.
