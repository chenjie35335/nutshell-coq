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
From NutFixed Require Import RFPortIntegerEffects.
From NutFixed Require Import RFPortJointCycle.
From NutFixed Require Import RFPortJointDynamic.
From NutFixed Require Import CSRPortLog RFPortJointMode RFPortJointActive RFPortJointStrict.
Module CSRPortStrictPrior.
Import RFJointCycle LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.
Definition requests incoming outgoing choices inputs result :=
 forall stores, actual_log choices inputs result stores ->
 forall e, List.In e lanes ->
 RFJointActive.prefix (RFJointMode.guarded (RFJointStrict.conditional incoming outgoing)) e (behead stores).
Lemma snoc choices start xs i final stores :
 logged choices start (rcons xs i) final stores ->
 exists earlier p v, logged choices start xs earlier p /\ stores=v::p.
Proof.
 move=> H. remember (rcons xs i) as ys eqn:Eq in H.
 destruct H as [|path previous prior sample states st Log Eval Root].
 - have E:=f_equal (@size C.sample) Eq. rewrite size_rcons in E. discriminate E.
 - have E:=f_equal (fun t:seq C.sample=>rev (behead (rev t))) Eq.
   rewrite !rev_rcons /= !revK in E. subst path.
   exists previous,prior,(C.current_values st). exact (conj Log erefl).
Qed.
Lemma truncate choices start (rule:RFJoint.rule) path final u prior :
 logged choices start path final (u::prior) ->
 forall suffix full entries, logged choices start (cat path suffix) full entries ->
 all_before rule (behead entries) -> all_before rule prior.
Proof.
 move=> Prefix suffix. elim/last_ind:suffix =>[|rest i IH] full entries L Before.
 - rewrite cats0 in L. rewrite (CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ L Prefix) in Before. exact Before.
 - rewrite -cats1 mathcomp.ssreflect.seq.catA cats1 in L.
   have [prev [p [v [Old E]]]]:=snoc _ _ _ _ _ _ L. subst entries.
   apply (IH _ _ Old). change (all_before rule p) in Before.
   destruct p as [|a p];first exact Before. move=> e M. exact (proj1 (Before e M)).
Qed.
Theorem smaller incoming outgoing choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJoint.proved outgoing -> RFJointDynamic.realizes incoming outgoing ->
 requests incoming outgoing choices inputs result ->
 forall start path rest, ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat path rest ->
 forall final u prior, logged choices start path final (u::prior) -> all_before outgoing prior.
Proof.
 move=> Run Valid Policy Req start path rest Init Split final u before Prefix.
 have [st [stores [Root [Actual _]]]]:=generated_observation _ _ _ Run.
 have A:=Req stores Actual. destruct Actual as [init [Start Log]].
 unfold ProtocolRun.initial_run in Init,Start. rewrite Init in Start.
 have Same:=Some_inj Start. subst init.
 apply (truncate _ _ outgoing _ _ _ _ Prefix rest (C.final_state result) stores).
 - by rewrite -Split.
 destruct stores as [|v past];first by move=> e M.
 have [p [previous [sample [w [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [Mode _]:=RFJointMode.history _ _ _ _ _ _ Init Log (RFJointMode.startup _ _ _ Run).
 apply (RFJointStrict.prior incoming outgoing Valid Policy _ _ _ _ _ _ Init Tail).
 move=> e M. apply (RFJointMode.controls _ _ _ (proj1 Mode)).
 exact (RFJointActive.prior _ _ _ _ _ _ _ _ Init Tail (A _ M)).
Qed.
Print Assumptions smaller.
End CSRPortStrictPrior.
