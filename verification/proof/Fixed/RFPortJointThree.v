From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortJoint RFPortPaired DUTAdd64Cone.
From NutFixed Require Import RFPortJointBus RFPortJointCycle RFPortJointActive.
From NutFixed Require Import RFPortJointWindow.
Module RFJointThree.
Import LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Theorem window choices inputs start xs states u w x past rest :
 samples inputs=xs++rest ->
 logged choices start xs states (u::w::x::past) ->
 exists p prev a s0 b s1 c
 (v:edge_view choices (F.Cycle (size p)) prev a s0)
 (wv:edge_view choices (F.Cycle (size p).+1) s0 b s1)
 (uv:edge_view choices (F.Cycle (size p).+2) s1 c states),
 x=lane_store v /\ w=lane_store wv /\ u=lane_store uv /\
 samples inputs=p++a::b::c::rest /\
 ProtocolRun.execute choices start p prev /\
 R.eval_module choices (F.Cycle (size p)) 1 [::lo_module_0] 0%num [::] prev a false=Some s0 /\
 R.eval_module choices (F.Cycle (size p).+1) 1 [::lo_module_0] 0%num [::] s0 b false=Some s1 /\
 R.eval_module choices (F.Cycle (size p).+2) 1 [::lo_module_0] 0%num [::] s1 c false=Some states /\
 logged choices start (rcons (rcons p a) b) s1 (w::x::past).
Proof.
 move=> Full Log.
 have [p2 [s1 [c [uv [Tail [U [Eq2 C2]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [p1 [s0 [b [wv [Mid [W [Eq1 C1]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [p [prev [a [v [Old [X [Eq0 C0]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Mid.
 subst xs p2 p1.
 have Saved:=RFJointBus.execution _ _ _ _ _ Old.
 have Seq:samples inputs=p++a::b::c::rest by rewrite Full -!cats1 -!catA.
 have Q:size (rcons p a)=(size p).+1 by rewrite size_rcons.
 have K:size (rcons (rcons p a) b)=(size p).+2 by rewrite size_rcons Q.
 clear Log Mid Full. revert C1. revert C2. revert W. revert U. revert wv. revert uv.
 (* Phase indices are normalized before exposing the dependent edge views. *)
 rewrite K Q.
 move=> uv wv U W C2 C1.
 exists p,prev,a,s0,b,s1,c,v,wv,uv.
 exact (conj X (conj W (conj U (conj Seq (conj Saved (conj C0 (conj C1 (conj C2 Tail)))))))).
Qed.
Print Assumptions window.
End RFJointThree.
