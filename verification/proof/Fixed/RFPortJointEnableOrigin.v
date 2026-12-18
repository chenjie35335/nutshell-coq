From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath PCPortRegisters CSRPortDecode.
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
From NutFixed Require Import RFPortJoint RFPortStorage RFPortIMC.
From NutFixed Require Import RFPortLogical.
From NutFixed Require Import RFPortCSRHistory RFPortJointWBIssueCapture RFPortJointWBIssueRegisters.
Module RFJointEnableOrigin.
Import RFPortJointWBIssueRegisters.RFPortJointWBIssueRegisters.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp R.eval_module.
Lemma initial choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc (reg Enable) (C.current_values st) = zeros 1 /\
 Store.acc (reg Enable) (C.next_registers st) = zeros 1.
Proof.
 move=> Init.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed Enable).
 exact (RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] (0%num)
    [::] [::] sample states _ _ _ _ _ _ _ nutcore_top_lookup (declared Enable) Q Frame Init).
Qed.
Theorem issue choices sample start past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true=Some start ->
 forall xs prev phase input states (v:edge_view choices phase prev input states),
 logged choices start xs prev past ->
 is_zero (Store.acc 8363%num (lane_store v))=false ->
 exists origin, RFCSRIssue.issued past=Some origin.
Proof.
 move=> Init. induction past as [|s rest IH].
 - move=> xs prev phase input states v Log. inversion Log;subst.
   have [st [Root [_ Z]]]:=initial _ _ _ Init.
   have P:=N.all_list_member _ _ _ _ RFPortJointWBIssueCapture.RFPortJointWBIssueCapture.paths (listed Enable).
   have Eq:=path_value (RFStorage.snapshot v) _ _ _ _ P.
   have Carry:=carry v Enable st Root.
   move=> Bad. change (is_zero (Store.acc (dest Enable) (lane_store v))=false) in Bad.
   unfold lane_store in Carry,Bad. by rewrite Eq Carry Z in Bad.
 - move=> xs prev phase input states v Log Live.
   cbn [RFCSRIssue.issued]. case Hit:(is_zero (Store.acc 8924%num s));last by exists s.
   have [p [before [i [w [Tail [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   subst s. have [Hold _]:=RFPortJointWBIssueCapture.RFPortJointWBIssueCapture.locked w v.
   change (is_zero (RFPortJointWBIssueCapture.RFPortJointWBIssueCapture.held Enable (lane_store v))=false) in Live.
   rewrite (Hold Hit Enable) in Live. exact (IH _ _ _ _ _ w Tail Live).
Qed.
Print Assumptions issue.
End RFJointEnableOrigin.
