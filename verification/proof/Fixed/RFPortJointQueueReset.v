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
From NutFixed Require Import RFPortJointWindow MemoryQueueResetProtocol.
Module RFJointQueueReset.
Import LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Lemma sample_bit choices inputs result xs i rest :
 generated_lo_run choices inputs=Some result ->
 samples inputs=xs++i::rest ->
 C.lookup 2%num i=Some [::size xs==0].
Proof.
 move=> Run Split.
 have Count:R.input_count inputs = size xs + size (i::rest).
 { transitivity (size (samples inputs)); first by rewrite /samples size_map size_iota.
   rewrite Split. exact (mathcomp.ssreflect.seq.size_cat _ _). }
 have Bound:size xs < R.input_count inputs.
 { rewrite Count. change (size xs < size xs + (size rest).+1). by rewrite addnS ltnS leq_addr. }
 have Eq:=f_equal (fun ys=>nth i ys (size xs)) Split.
 change (nth i (samples inputs) (size xs) = nth i (cat xs (i::rest)) (size xs)) in Eq.
 rewrite mathcomp.ssreflect.seq.nth_cat ltnn subnn /samples (nth_map 0) in Eq; last by rewrite size_iota.
 rewrite nth_iota in Eq;last exact Bound. rewrite add0n in Eq.
 have At:i=sample_at inputs (size xs):=Logic.eq_sym Eq. rewrite At. exact (ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run _ Bound).
Qed.
Lemma count choices start xs states stores : logged choices start xs states stores -> size xs=size stores.
Proof. move=>Log. induction Log;first reflexivity. by rewrite size_rcons IHLog. Qed.
Theorem reset choices inputs result start xs states s past rest :
 generated_lo_run choices inputs=Some result ->
 samples inputs=xs++rest ->
 logged choices start xs states (s::past) ->
 Store.acc 10158%num s=[::size past==0].
Proof.
 move=> Run Full Log.
 have [p [prev [i [v [Older [Eq [Shape Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 rewrite Shape -cats1 -catA in Full.
 have Bit:=sample_bit _ _ _ p i rest Run Full.
 rewrite Eq -(count _ _ _ _ _ Older).
 exact (MemoryQueueResetProtocol.MemoryQueueResetProtocol.from_sample v true _ Eval Bit).
Qed.
Print Assumptions reset.
End RFJointQueueReset.
