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
Module RFJointLoads.
Import ReferenceLoads RFWriteback RFLaneEvent RFCommit RFCapture.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.
Definition timing op u w stalls d older :=
 match byte_kind op with
 | Some _=>exists sent rest,
  older=sent::rest /\ Store.acc 11052%num sent=[::true] /\ Store.acc 11052%num d=[::false] /\
  Store.acc 80153%num sent=zeros 3 /\ RFJointLoadIssue.normal op /\
  RFJointOperands.issued false u w (stalls++[::d]) sent rest /\ RFJointImmOwner.source u rest
 | None=>Store.acc 11052%num d=[::true] /\ low 3 (RFLoadOffset.requested op u)=zeros 3
 end.
Inductive accepts e u w past : Prop :=
 | commit isa d stalls older :
   let op:=RFLoadISAName.correct_reference_op isa in
   selected e u=Some (output op) -> wrote (index e) w=true ->
   past=stalls++d::older -> owner past=Some d -> Store.acc 8279%num w=from_nat 3 (code LsuLane) ->
   Store.acc 80153%num d=zeros 3 -> Store.acc 8366%num d=RFLoadControl.tagbits op ->
   Store.acc 11054%num u=[::true] -> RFLoadBuffered.holds (w::stalls) ->
   timing op u w stalls d older -> accepts e u w past.
Theorem checked:RFJointDynamic.realizes accepts RFLoads.accepts.
Proof.
 move=> old Valid choices init start xs final u w past Init Log Earlier e Event.
 destruct Event as [isa d stalls older op Sel Hit Eq Own Unit Idle Tag Pop Held Time].
 subst past. apply (RFLoadHistory.checked _ _ _ _ _ _ _ _ Log).
 apply (RFLoadHistory.commit _ _ _ _ op d stalls older Sel Hit Logic.eq_refl Own Unit Idle Tag Pop Held).
 unfold timing in Time. unfold RFLoadHistory.schedule.
 case K:(byte_kind op)=>[k|] in Time |- *;last exact Time.
 have [sent [rest [E [Written [Saved [State [Normal [Left Right]]]]]]]]:=Time. subst older.
 exists sent,rest. split;first reflexivity. split;first exact Written. split;first exact Saved.
 exact (RFJointLoadIssue.derived _ Valid choices init start xs final u w (stalls++[::d]) sent rest op Init
    ltac:(by rewrite -catA) ltac:(by rewrite -catA) Normal Left Right State).
Qed.
Print Assumptions checked.
End RFJointLoads.
