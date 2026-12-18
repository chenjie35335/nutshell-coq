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
From NutFixed Require Import RFPortJointCycle CSRPortMisaStep CSRPortMisaHistory CSRPortIRQPorts FixedCSRXLen.
Module RFJointMode.
Import LoRunPrefixSamples.LoRunPrefixSamples CSRPortIRQPorts.CSRPortIRQPorts.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Definition high (xs:seq C.sample) :=
 match xs with [::] => True | first::_ => C.lookup 2%num first=Some [::true] end.
Fixpoint prior (stores:seq Store.t) : Prop :=
 match stores with
 | [::] => True
 | u::past => prior past /\ (past<>[::] -> FixedCSRXLen.FixedCSRXLen.rv64 u)
 end.
Lemma history choices input start xs final stores :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] input true=Some start ->
 logged choices start xs final stores -> high xs ->
 prior stores /\
 match xs with [::] => final=start /\ stores=[::]
 | _::_ => CSRPortMisaStep.CSRPortMisaStep.saved misa_reset final end.
Proof.
 move=> Init Log. induction Log as [|p prev past sample states st Log IH Eval Root].
 - move=> _. exact (conj Logic.I (conj Logic.eq_refl Logic.eq_refl)).
 - destruct p as [|first rest].
   + move=> High. have [_ [Same Empty]]:=IH Logic.I. subst prev past.
     have [Saved _]:=CSRPortMisaStep.CSRPortMisaStep.step _ _ _ _ _ _
      (CSRPortMisaStep.CSRPortMisaStep.initial _ _ _ Init) Logic.eq_refl (or_intror High) Eval.
     exact (conj (conj Logic.I (fun Contra=>False_ind _ (Contra Logic.eq_refl))) Saved).
   + move=> High. have [Older Saved]:=IH High.
     have [Next Data]:=CSRPortMisaHistory.CSRPortMisaHistory.keep _ _ _ _ _ Saved Eval.
     split;last exact Next. split; first exact Older.
     move=> _. by rewrite /FixedCSRXLen.FixedCSRXLen.rv64 (Data st Root).
Qed.
Lemma startup choices inputs result :
 generated_lo_run choices inputs=Some result -> high (samples inputs).
Proof.
 move=> Run. unfold samples.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs)=>[|k];first exact Logic.I.
 have Pos:0<LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
 exact (ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run 0 Pos).
Qed.
Definition guarded (rule:RFJoint.rule):RFJoint.rule :=
 fun e u w past=>FixedCSRXLen.FixedCSRXLen.rv64 u -> rule e u w past.
Lemma lift rule e u past :
 prior (u::past) -> RFJoint.aligned_step (guarded rule) e u past ->
 RFJoint.aligned_step rule e u past.
Proof.
 destruct past as [|w past];first by move=> _ H.
 move=> [_ Mode] [Idle|Hit];first by left.
 right. exact (Hit (Mode ltac:(discriminate))).
Qed.
Lemma controls rule e stores :
 prior stores -> RFJoint.controls (guarded rule) e stores -> RFJoint.controls rule e stores.
Proof.
 induction stores as [|u past IH];first by move=> _ _.
 move=> P [Old Current]. split;first exact (IH (proj1 P) Old).
 move=> Live Idle. exact (lift _ _ _ _ P (Current Live Idle)).
Qed.
Theorem discharge rule choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJointCycle.supported (guarded rule) choices inputs result ->
 RFJointCycle.supported rule choices inputs result.
Proof.
 move=> Run Req e Member st stores Root Actual On.
 have [Before Current]:=Req e Member st stores Root Actual On.
 have [start [Init Log]]:=Actual.
 destruct stores as [|u past];first exact (conj (fun _ _=>Logic.I) Current).
 have [Valid _]:=history _ _ _ _ _ _ Init Log (startup _ _ _ Run).
 have [p [previous [sample [v [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have State:=view_root v. rewrite Root in State. have Same:=Some_inj State.
 subst u. split.
 - move=> lane In. exact (controls _ _ _ (proj1 Valid) (Before lane In)).
 - rewrite Same in Current |- *. exact (lift _ _ _ _ Valid Current).
Qed.
Print Assumptions discharge.
End RFJointMode.
