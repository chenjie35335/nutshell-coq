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
From NutFixed Require Import RFPortJointReadAlign RFPortJointLoadCW RFPortJointLoadWindow RFPortJointUnitCapture RFPortJointThree RFPortJointActive.
Module RFJointLoadDispatch.
Import ReferenceLoads RFWriteback RFLaneEvent RFCommit RFCapture RFJointLoadWindow
 LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.
Definition address_inputs op u w d sent older :=
 (RFJointLoadIssue.normal op /\ RFJointOperands.issued false u w [::d] sent older /\
  RFJointImmOwner.source u older) \/
 (exists sp,op=RFJointLoadPair.key sp /\ RFJointLoadPair.issue sp u w [::d] sent older /\
  RFJointFormatOwner.source (RFJointLoadCW.format sp) u older /\
  RFJointLiteral.selected u (RFJointLoadCW.format sp) 52564%num).
Definition timing op u w d older :=
 match byte_kind op with
 | Some _ => exists sent tail, older=sent::tail /\ accepted sent tail /\ quiet [::w;d] /\
     Store.acc 80153%num sent=zeros 3 /\ address_inputs op u w d sent tail
 | None => accepted d older /\ quiet [::w]
 end.
Definition request e u w past :=
 match past with
 | [::]=>False
 | d::older=>exists isa, let op:=RFLoadISAName.correct_reference_op isa in
   selected e u=Some (output op) /\ Store.acc 8367%num d=from_nat 3 (code LsuLane) /\
   Store.acc 80153%num d=zeros 3 /\ Store.acc 8366%num d=RFLoadControl.tagbits op /\
   timing op u w d older
 end.
Theorem verified choices inputs result start xs states u w d older rest e :
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::w::d::older) ->
 RFJointActive.fired d -> owner (d::older)=Some d -> wrote (index e) w=true ->
 request e u w (d::older) -> RFJointLoadCW.loads e u w (d::older).
Proof.
 move=> Run Init Seq Log Fire Owner Hit [isa].
 cbn zeta. move=> [Sel [Unit [Idle [Tag Time]]]].
 have [p [prev [a [s0 [b [s1 [c [v [wv [uv [X [W [U _]]]]]]]]]]]]]:=
   RFJointThree.window _ _ _ _ _ _ _ _ _ _ Seq Log.
 have FU:Store.acc 8279%num w=from_nat 3 (code LsuLane).
 { have Cap:=RFPortJointUnitCapture.RFPortJointUnitCapture.unit_at_wb v wv ltac:(rewrite -X;exact Fire).
   by rewrite W Cap -X Unit. }
 unfold ProtocolRun.initial_run in Init.
 unfold timing in Time. case Kind:(byte_kind (RFLoadISAName.correct_reference_op isa))=>[k|] in Time.
 - have [sent [tail [Eq [Grant [Wait [State Source]]]]]]:=Time. subst older.
   have [Pop [Sent Kept]]:=dequeue choices _ start inputs result Init Run xs states u [::w;d] sent tail rest e
      (RFLoadISAName.correct_reference_op isa) Seq Log Sel Grant Wait.
   have Saved:=List.Forall_inv (List.Forall_inv_tail Kept).
   have Before:RFLoadBuffered.holds [::w] by constructor;[exact (List.Forall_inv Kept)|constructor].
   case:Source=>[Normal|[sp [Key Access]]].
   + left. apply (RFJointLoads.commit _ _ _ _ isa d [::] (sent::tail) Sel Hit Logic.eq_refl Owner FU Idle Tag Pop Before).
     rewrite /RFJointLoads.timing Kind. exists sent,tail.
     exact (conj Logic.eq_refl (conj Sent (conj Saved (conj State Normal)))).
   + right. rewrite Key in Sel Tag.
     apply (RFJointLoadCW.commit _ _ _ _ sp d [::] (sent::tail) Sel Hit Logic.eq_refl Owner FU Idle Tag Pop Before).
     exists sent,tail. exact (conj Logic.eq_refl (conj Sent (conj Saved (conj State Access)))).
 - have [Grant Wait]:=Time. unfold lane_store in U.
   have Align:=RFJointReadAlign.doubleword (RFStorage.snapshot uv) e (RFLoadISAName.correct_reference_op isa) ltac:(rewrite -U;exact Sel) Kind.
   rewrite -U in Align.
   have [Pop [Sent Kept]]:=dequeue choices _ start inputs result Init Run xs states u [::w] d older rest e
      (RFLoadISAName.correct_reference_op isa) Seq Log Sel Grant Wait.
   left. apply (RFJointLoads.commit _ _ _ _ isa d [::] older Sel Hit Logic.eq_refl Owner FU Idle Tag Pop Kept).
   rewrite /RFJointLoads.timing Kind. exact (conj Sent Align).
Qed.
Print Assumptions verified.
End RFJointLoadDispatch.
