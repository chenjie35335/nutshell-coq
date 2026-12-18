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
From NutFixed Require Import LSUResponseHistory LSUResponseStarted RFPortJointTimeline.
Module RFJointLoadDepth.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Lemma count choices start xs states stores : logged choices start xs states stores -> size xs=size stores.
Proof. move=>Log. induction Log;first reflexivity. by rewrite size_rcons IHLog. Qed.
Lemma execution choices initial xs states stores :
 logged choices initial xs states stores -> ProtocolRun.execute choices initial xs states.
Proof.
 move=> Log. induction Log as [|p prev tail sample states st Log IH Eval Root];first reflexivity.
 unfold ProtocolRun.execute in IH |- *.
 rewrite -cats1 R.execute_samples_append add0n IH. exact (f_equal (fun outcome:option C.circuit_state => match outcome with Some s => Some s | None => None end) Eval).
Qed.
Theorem age choices init start xs states d older (narrow:bool) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs states (d::older) ->
 Store.acc 80458%num d=[::narrow;true] ->
 if narrow then 1<size older else 0<size older.
Proof.
 move=> Init Log Status.
 have [q [prev [i [v [Mid [D _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have Trace:=execution _ _ _ _ _ Mid.
 subst d.
 rewrite -(count _ _ _ _ _ Mid).
 case:narrow Status=> Status.
 - have [prefix [input [before [prior [Eq [Run [_ [Wait _]]]]]]]]:=
    LSUResponseHistory.LSUResponseHistory.narrow choices init start q _ _ _ _ v Init Trace Status.
   have N:=LSUResponseStarted.LSUResponseStarted.waiting choices init start prefix _ _ _ _ prior Init Run Wait.
   rewrite Eq size_rcons. exact (RFJointTimeline.nonempty _ N).
 - have N:=LSUResponseStarted.LSUResponseStarted.waiting choices init start q _ _ _ _ v Init Trace Status.
   exact (RFJointTimeline.nonempty _ N).
Qed.
Print Assumptions age.
End RFJointLoadDepth.
