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
From NutFixed Require Import RFPortJointTokenIdle RFPortJointTokenQuietTypes.
Module RFJointFaultNoHit.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Section Edge.
Context {choices p0 prev i0 s0} (v:edge_view choices p0 prev i0 s0).
Local Notation x:=(lane_store v).
Local Notation snap:=(PCPortRegisters.PCPortRegisters.snap v).
Theorem absent: Store.acc 3566%num x=[::false] -> Store.acc 4936%num x=[::false].
Proof.
 move=> Token.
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
Qed.
End Edge.
Print Assumptions absent.
End RFJointFaultNoHit.
