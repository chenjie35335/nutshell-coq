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
From NutFixed Require Import RFPortJointDynamic RFPortJointOperands RFPortJointImmOwner RFPortJointLoadIssue
 RFPortLoadHistoryOwner RFPortLoadHistoryControl RFPortLoadHistoryBuffered RFPortLoadHistoryOffset RFPortLoadReference RFPortLoadISAName RFPortLoadEffects.
From NutFixed Require Import RFPortJointLoadPair RFPortJointLiteral RFPortJointFormatOwner RFPortJointFormat
 RFPortJointCycle RFPortLoadHistoryLow RFPortLoadHistoryIssue RFPortJointLoads.
Module RFJointLoadCW.




Import ReferenceLoads RFWriteback RFLaneEvent RFCommit RFCapture.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.
Definition format (sp:bool):=if sp then RFJointFormat.LWSP else RFJointFormat.LW.
Theorem inputs old (Valid:RFJoint.proved old) choices init start xs final u w newer x older sp :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (u::w::newer++x::older) ->
 RFJointCycle.all_before old (w::newer++x::older) ->
 RFJointLoadPair.issue sp u w newer x older -> RFJointFormatOwner.source (format sp) u older ->
 RFJointLiteral.selected u (format sp) 52564%num ->
 Store.acc 80153%num x=zeros 3 -> RFLoadLow.operands (RFJointLoadPair.key sp) u x.
Proof.
 move=> Init Log Earlier Access Src Sel Idle.
 split;first exact Idle. split;first exact (RFJointLoadPair.low_base _ Valid _ _ _ _ _ _ _ _ _ _ sp Init Log Earlier Access).
 have [_ [issue [Pulse Value]]]:=RFJointFormatOwner.actual _ _ _ _ _ _ _ _ _ _ _ Init Log Src.
 have [px [sx AtX]]:=RFProduct.suffix _ _ _ _ _ Log (u::w::newer) (x::older) Logic.eq_refl.
 have [_ [_ Low]]:=RFLoadIssue.joint _ _ _ _ _ _ _ AtX Pulse.
 have [a [b [c [d [_ [_ [r [t [Snap U]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have Ref:=RFJointLiteral.actual Snap (format sp) 52564%num ltac:(rewrite U;exact (RFJointFormatOwner.size_word _ _ _ Src)) ltac:(by rewrite U).
 rewrite U in Ref. by rewrite /RFLoadOffset.offset Low Value Ref.
Qed.
Definition timing sp u w stalls d older :=
 exists sent rest, older=sent::rest /\ Store.acc 11052%num sent=[::true] /\ Store.acc 11052%num d=[::false] /\
 Store.acc 80153%num sent=zeros 3 /\ RFJointLoadPair.issue sp u w (stalls++[::d]) sent rest /\
 RFJointFormatOwner.source (format sp) u rest /\ RFJointLiteral.selected u (format sp) 52564%num.
Inductive accepts e u w past : Prop :=
 | commit sp d stalls older :
   let op:=RFJointLoadPair.key sp in
   selected e u=Some (output op) -> wrote (index e) w=true ->
   past=stalls++d::older -> owner past=Some d -> Store.acc 8279%num w=from_nat 3 (code LsuLane) ->
   Store.acc 80153%num d=zeros 3 -> Store.acc 8366%num d=RFLoadControl.tagbits op ->
   Store.acc 11054%num u=[::true] -> RFLoadBuffered.holds (w::stalls) ->
   timing sp u w stalls d older -> accepts e u w past.
Theorem checked:RFJointDynamic.realizes accepts RFLoads.accepts.
Proof.
 move=> old Valid choices init start xs final u w past Init Log Earlier e Event.
 destruct Event as [sp d stalls older op Sel Hit Eq Own Unit Idle Tag Pop Held Time].
 subst past. apply (RFLoadHistory.checked _ _ _ _ _ _ _ _ Log).
 apply (RFLoadHistory.commit _ _ _ _ op d stalls older Sel Hit Logic.eq_refl Own Unit Idle Tag Pop Held).
 have [sent [rest [E [Written [Saved [State [Left [Right Decode]]]]]]]]:=Time. subst older.
 have Values:=inputs _ Valid choices init start xs final u w (stalls++[::d]) sent rest sp Init
    ltac:(by rewrite -catA) ltac:(by rewrite -catA) Left Right Decode State.
 have SomeByte:byte_kind op<>None by unfold op;destruct sp;discriminate.
 unfold RFLoadHistory.schedule. destruct (byte_kind op);last contradiction.
 exists sent,rest. split;first reflexivity. exact (conj Written (conj Saved Values)).
Qed.
Definition loads:=RFJoint.union RFJointLoads.accepts accepts.
Theorem policy:RFJointDynamic.realizes loads RFLoads.accepts.
Proof. exact (RFJointDynamic.combine _ _ _ RFJointLoads.checked checked). Qed.
Print Assumptions policy.
End RFJointLoadCW.
