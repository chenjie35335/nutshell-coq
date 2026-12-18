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
Module RFJointDynamic.
Module J:=RFJoint.
Import RFJointCycle.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.
(* The induction hypothesis may come from a larger set of operations than
   the subfamily handled on the current edge. *)
Definition realizes (incoming outgoing:J.rule) :=
 forall prior, J.proved prior ->
 forall choices init start xs final u w past,
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (u::w::past) ->
 all_before prior (w::past) ->
 forall e, incoming e u w past -> outgoing e u w past.
Lemma join a b c d : realizes a b -> realizes c d -> realizes (J.union a c) (J.union b d).
Proof.
 move=> L H prior V choices init start xs final u w past Init Log Earlier e [A|C].
 - left. exact (L prior V _ _ _ _ _ _ _ _ Init Log Earlier e A).
 - right. exact (H prior V _ _ _ _ _ _ _ _ Init Log Earlier e C).
Qed.
Lemma combine a b c : realizes a c -> realizes b c -> realizes (J.union a b) c.
Proof.
 move=> L H prior V choices init start xs final u w past Init Log Earlier e [A|B].
 - exact (L prior V _ _ _ _ _ _ _ _ Init Log Earlier e A).
 - exact (H prior V _ _ _ _ _ _ _ _ Init Log Earlier e B).
Qed.
Section Proof.
Variables incoming outgoing:J.rule.
Hypothesis Valid:J.proved outgoing.
Hypothesis policy:realizes incoming outgoing.
Lemma step choices init start xs final u past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (u::past) ->
 all_before outgoing past ->
 forall e, J.aligned_step incoming e u past -> J.aligned_step outgoing e u past.
Proof.
 destruct past as [|w past];first by move=>_ _ _ e H.
 move=> Init Log Old e [Idle|Write];first by left.
 right. exact (policy outgoing Valid _ _ _ _ _ _ _ _ Init Log Old e Write).
Qed.
Lemma history choices init start xs final stores :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final stores ->
 all_before incoming stores -> all_before outgoing stores.
Proof.
 move=> Init Log. induction Log as [|p previous past sample states st Log IH Eval Root].
 - move=> _ e _. exact Logic.I.
 - move=> Request.
   have Earlier:all_before outgoing past.
   { apply IH. move=> e Member. exact (proj1 (Request e Member)). }
   have Full:=RFObservation.append _ _ _ _ _ _ _ _ Log Eval Root.
   move=> e Member. split;first exact (Earlier e Member).
   move=> Live Run. exact (step _ _ _ _ _ _ _ Init Full Earlier e ((proj2 (Request e Member)) Live Run)).
Qed.
Theorem generated choices inputs result :
 generated_lo_run choices inputs=Some result -> supported incoming choices inputs result ->
 RFIMC.nonzero_gprs choices inputs result.
Proof.
 move=> Run Req. apply (RFJointAssertions.all_registers outgoing Valid choices inputs result Run).
 move=> e Member st stores Root Actual On.
 have [Before Final]:=Req e Member st stores Root Actual On.
 have [start [Init Log]]:=Actual.
 destruct stores as [|u past]; first exact (conj Logic.I Final).
 have [p [previous [sample [v [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 unfold ProtocolRun.initial_run in Init.
 have Old:=history _ _ _ _ _ _ Init Tail Before.
 have State:=view_root v. rewrite Root in State. have Same:=Some_inj State.
 change (J.aligned_step incoming e (C.current_values st) past) in Final.
 rewrite Same in Final |- *. subst u. split;first exact (Old e Member).
 exact (step _ _ _ _ _ _ _ Init Log Old e Final).
Qed.
End Proof.
Print Assumptions history.
Print Assumptions generated.
End RFJointDynamic.
