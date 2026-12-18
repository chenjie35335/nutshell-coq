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
From NutFixed Require Import RFPortForwardOperands RFPortForwardHazard RFPortForwardIssue RFPortForwardLedger RFPortForwardSchedule RFPortCSRHistory.
From NutFixed Require Import RFPortJointReads RFPortForwardBank ForwardNodes.
From NutFixed Require Import RFPortJointOperands RFPortJointCycle RFPortDivUnsigned RFPortMulMore RFPortIntegerEffects.
From NutFixed Require Import RFPortJointDividerRequest RFPortJointDividerFormat RFPortJointUnsignedOwner
 RFPortDivider RFPortDivUnsignedWord RFPortSignedDIV RFPortSignedREM RFPortSignedWord RFPortJointRegister.
From NutFixed Require Import RFPortJointDivide RFPortJointDividerClock RFPortJointMultiply RFPortJointRegisterHeld RFPortJointRegisterTags RFPortJointRegisterKind.
From NutFixed Require Import RFPortJointRegisterMDU RFPortJointUnitCapture RFPortJointWindow
 RFPortJointMulHistory RFPortJointMulPhase RFPortJointMulSignals RFPortJointNoAGates.
Module RFJointMulTiming.
Import LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Lemma bit k: nth false (from_nat 7 (RFJointMultiply.tag k)) 2=false.
Proof. destruct k as [| |[]]; reflexivity. Qed.
Lemma before (past:seq Store.t): RFJointMulPhase.previous 4 past -> RFJointRegisterMDU.window past.
Proof.
 case:past=> [|a [|b [|c [|d tail]]]] [Size Holds];try discriminate.
 exists a,b,c,d,tail. split;first reflexivity. cbn [take] in Holds. rewrite take0 in Holds. exact Holds.
Qed.
Theorem multiply choices inputs result start xs rest states u w d older k:
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start -> samples inputs=xs++rest ->
 logged choices start xs states (u::w::d::older) ->
 Store.acc 75994%num d=[::true] -> is_zero (Store.acc 8856%num d)=false ->
 Store.acc 8279%num w=from_nat 3 2 ->
 Store.acc 76045%num d=from_nat 7 (RFJointMultiply.tag k) ->
 RFJointRegisterMDU.timing (RFJointMultiply.output k) u d older.
Proof.
 move=> Run Init Seq Log Live Fire Unit Tag.
 have [p [prev [i [uv [Tail [_ [Eq1 _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W [Eq2 _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [r [st [a [v [Old [X [Eq3 _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Mid.
 have Full:samples inputs=r++a::j::i::rest by rewrite Seq Eq1 Eq2 Eq3 -!cats1 -!catA.
 have D:RFJointMulSignals.division d=false by rewrite /RFJointMulSignals.division Tag bit.
 subst w d.
 have Cap:=RFPortJointUnitCapture.RFPortJointUnitCapture.unit_at_wb v wv Fire.
 have Size:=RFJointNoAGates.w8367 (RFStorage.snapshot v).
 have Same: Store.acc 8367%num (lane_store v)=from_nat 3 2.
 { rewrite Cap in Unit. exact (Logic.eq_trans (Logic.eq_sym (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Size)) Unit). }
 left. exists k. split;first reflexivity.
 exact (before _ (RFJointMulHistory.window _ _ _ _ _ _ _ _ _ _ _ v Run Init Old Full Same Live D Fire)).
Qed.
Print Assumptions multiply.
End RFJointMulTiming.
