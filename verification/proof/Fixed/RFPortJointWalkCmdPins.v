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
From NutFixed Require Import RFPortJointTokenInput RFPortJointClockEX RFPortJointWalkCmd TLBExecution PCPortRegisters.
Module RFJointWalkCmdPins.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointBits RFJointPageFinish RFJointTokenInput RFJointWalkCmd ActualFlatEdgeView ActualRegisterLane.
Lemma m3559:check_node dictionary lo_module_0_stmt_99194.
Proof. vm_compute;reflexivity. Qed.
Lemma t100:check_wire S.table S.base 100%num 4.
Proof. vm_compute;reflexivity. Qed.
Lemma t3560:check_wire S.table S.base 3560%num 4.
Proof. vm_compute;reflexivity. Qed.
Lemma p3619:chain S.table S.base CheckerWiring.regs 4 3619%num 3560%num [::99321].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Pair.
Context {choices p0 p1 prev i0 s0 i1 s1}
 (v:edge_view choices p0 prev i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Local Notation snap:=(PCPortRegisters.PCPortRegisters.snap v).
Lemma kept3619:Store.acc 3726%num x=[::false] -> Store.acc 3619%num y=Store.acc 3619%num x.
Proof.
 move=> Cold.
 have [_ P]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m3559)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in P. cbn [LoFirrtl.type_of_fexpr] in P.
 have Q:=carry w Command _ (view_root v).
 rewrite (next v Command) /body /width T.value_ref /reg in Q.
 unfold lane_store in Cold,Q |- *.
 rewrite (wire snap _ _ t100) (wire snap _ _ t3560) Cold in P.
 rewrite (path_value (PCPortRegisters.PCPortRegisters.snap w) _ _ _ _ p3619) (path_value snap _ _ _ _ p3619) Q P.
 change (C.fit (Fuint 4) (C.fit (Fuint 4) (C.fit (Fuint 4) (zext 0 (Store.acc 3560%num (C.current_values (view_state v))))))=C.fit (Fuint 4) (Store.acc 3560%num x)).
 by rewrite zext0 !CheckerWiring.fitted_twice.
Qed.
End Pair.
Print Assumptions kept3619.
End RFJointWalkCmdPins.
