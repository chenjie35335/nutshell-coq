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
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutFixed Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutFixed Require Import RFPortShiftRef RFPortDivider RFPortDivUnsigned. From NutProof Require Import MUL64Arithmetic Word32SignExtensionFacts.
From NutFixed Require Import RFPortLoadBindings RFPortLoadRoute RFPortLoadReference RFPortLoadSelect RFPortLoadOffset RFPortLoadPartial RFPortLoadReferenceShift.
From NutFixed Require Import RFPortLoadEffects RFPortLoadHistoryOwner.
Module RFLoadRefine.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.pending C.type_env regs R.eval_module.
Section Rule.
Variables (before after:RFJoint.rule).
Hypothesis improve : forall choices initial xs states e s prev past,
 logged choices initial xs states (s::prev::past) ->
 before e s prev past -> after e s prev past.
Section Step.
Context {choices:LoFormalExpr.LoFormalExpr.invalid_choices} {initial:C.circuit_state}.
Lemma step xs states e s stores :
 logged choices initial xs states (s::stores) ->
 RFJoint.aligned_step before e s stores -> RFJoint.aligned_step after e s stores.
Proof.
 case:stores=>[|prev past] Log; first exact (fun h=>h).
 move=> [No|Hit];first by left. right. exact (improve _ _ _ _ _ _ _ _ Log Hit).
Qed.
Lemma prefix e stores : forall xs states,
 logged choices initial xs states stores ->
 RFJoint.controls before e stores -> RFJoint.controls after e stores.
Proof.
 induction stores as [|s past IH]; move=> xs states Log; first exact (fun h=>h).
 move=> [Tail Next].
 have [ys [prior Earlier]]:=RFProduct.suffix _ _ _ _ _ Log [::s] past Logic.eq_refl.
 split; first exact (IH _ _ Earlier Tail).
 move=> A B. exact (step _ _ _ _ _ Log (Next A B)).
Qed.
End Step.
Lemma refine_controls e choices inputs result :
 RFJoint.obligation before e choices inputs result ->
 RFJoint.obligation after e choices inputs result.
Proof.
 move=> Rule st stores Root Actual Enabled.
 have [Prior Final]:=Rule st stores Root Actual Enabled.
 have [start [Init Log]]:=Actual. clear Actual.
 case:stores Log Prior Final=>[|s stores] Log Prior Final; first exact (conj Prior Final).
 have [ys [prior Earlier]]:=RFProduct.suffix _ _ _ _ _ Log [::s] stores Logic.eq_refl.
 have [p [old [i [v [_ [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 rewrite (view_root v) in Root. have Same:=Some_inj Root. subst st. subst s.
 exact (conj (prefix e _ _ _ Earlier Prior) (step _ _ e _ _ Log Final)).
Qed.
End Rule.
Theorem loads other e choices inputs result :
 RFJoint.obligation (RFJoint.union other RFLoadHistory.accepts) e choices inputs result ->
 RFJoint.obligation (RFJoint.union other RFLoads.accepts) e choices inputs result.
Proof.
 apply refine_controls. move=> ch init xs states en s prev past Log [Else|Load].
 - by left.
 - right. exact (RFLoadHistory.checked _ _ _ _ _ _ _ _ Log Load).
Qed.
Print Assumptions loads.
End RFLoadRefine.
