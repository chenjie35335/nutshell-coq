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
Module RFJointWindow.
Import LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.
Lemma peel choices initial xs states s stores :
 logged choices initial xs states (s::stores) ->
 exists prefix previous sample (view:edge_view choices (F.Cycle (size prefix)) previous sample states),
 logged choices initial prefix previous stores /\ s=lane_store view /\ xs=rcons prefix sample /\
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] previous sample false=Some states.
Proof.
 move=> Log. remember (s::stores) as ss eqn:Eq in Log.
 destruct Log as [|p prev prior sample states st Log Eval Root];first discriminate Eq.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 injection Eq as Curr Past. subst prior. subst s.
 exists p,prev,sample,v. split;first exact Log.
 rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 exact (conj Logic.eq_refl (conj Logic.eq_refl Eval)).
Qed.
Section Transfer.
Variables (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (inputs:seq (VarOrder.T*seq bits)).
Variables (incoming outgoing:RFJoint.rule).
Definition refines :=
 forall start xs states u w x older rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::w::x::older) ->
 forall e, RFJointActive.current incoming e u (w::x::older) ->
 RFJointActive.current outgoing e u (w::x::older).
Hypothesis trans:refines.
Lemma current start xs states u past rest :
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::past) ->
 forall e, RFJointActive.current incoming e u past -> RFJointActive.current outgoing e u past.
Proof.
 destruct past as [|w tail];first exact (fun _ _ _ _ _=>Logic.I).
 destruct tail as [|x older];first exact (fun _ _ _ _ _=>Logic.I).
 exact (trans start xs states u w x older rest).
Qed.
Lemma prefix start xs states stores rest :
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states stores ->
 forall e, RFJointActive.prefix incoming e stores -> RFJointActive.prefix outgoing e stores.
Proof.
 move=> Init Full Log. revert rest Full.
 induction Log as [|p prev past sample states st Log IH Eval Root].
 - exact (fun _ _ _ _=>Logic.I).
 - move=> rest Full e [Old Step]. split.
   + refine (IH (sample::rest) _ e Old). by rewrite Full -cats1 -catA.
   + move=> Run Free. exact (current _ _ _ _ _ _ Init Full
        (RFObservation.append _ _ _ _ _ _ _ _ Log Eval Root) e (Step Run Free)).
Qed.
Theorem supported result :
 RFJointActive.supported incoming choices inputs result ->
 RFJointActive.supported outgoing choices inputs result.
Proof.
 move=> Req e M st stores Root Actual On.
 have [Before Last]:=Req e M st stores Root Actual On.
 have [start [Init Log]]:=Actual. destruct stores as [|u past];first exact (conj (fun _ _=>Logic.I) Logic.I).
 have [p [prev [i [v [Tail [U [P Eval]]]]]]]:=peel _ _ _ _ _ _ Log.
 have State:=view_root v. rewrite Root in State. have Same:=Some_inj State.
 split.
 - rewrite -cats1 in P. exact (fun lane H=>prefix _ _ _ _ _ Init P Tail lane (Before lane H)).
 - rewrite Same in Last |- *. subst u. exact (current _ _ _ _ _ [::] Init (Logic.eq_sym (cats0 _)) Log e Last).
Qed.
End Transfer.
Print Assumptions supported.
End RFJointWindow.
