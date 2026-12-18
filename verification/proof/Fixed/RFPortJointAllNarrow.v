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
From NutFixed Require Import RFPortJointLoadGrant RFPortJointGrant RFPortJointLoadActual RFPortJointLoadBase RFPortJointLoadQuiet
 RFPortJointLoadIdle RFPortJointLoadSlot RFPortJointWaitHistory RFPortJointTicket RFPortJointDestinationISA
 RFPortJointPCOrigin CSRPortDecoderFault.
From NutFixed Require Import RFPortJointCompressedBytes RFPortJointCompressedActual RFPortJointCompressedGrant.
Module RFJointAllNarrow.
Import ReferenceLoads RFWriteback RFLaneEvent RFCommit RFCapture RFJointLoadWindow
 LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.

(* The consumed narrow response came from the preceding cycle.
   Its address offset is calculated from the actual issued instruction. *)
Definition flight op d older :=
 (exists k,byte_kind op=Some k) /\
 exists sent before ys, older=sent::before::ys /\ accepted sent (before::ys) /\
 RFJointWaitHistory.held sent /\ RFJointWaitHistory.held before /\
 RFJointGrant.granted false d older.
Definition request e u (_:Store.t) past :=
 match past with
 | [::]=>False
 | d::older=>exists op,selected e u=Some (output op) /\ flight op d older
 end.
Lemma category op k:byte_kind op=Some k ->
 RFJointLoadIssue.normal op \/ exists sp,op=RFJointCompressedBytes.key sp.
Proof.
 destruct op;move=> H;try discriminate H;try (left;reflexivity).
 - right. exists true. reflexivity.
 - right. exists false. reflexivity.
Qed.
Lemma pair sp : RFJointLoadPair.key sp=RFJointCompressedBytes.key sp.
Proof. by destruct sp. Qed.
Theorem measured old (Valid:RFJoint.proved old) choices inputs result start xs states u w d older rest e :
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=xs++rest ->
 logged choices start xs states (u::w::d::older) ->
 RFJointActive.valid u -> RFJointActive.fired d -> owner (d::older)=Some d -> wrote (index e) w=true ->
 RFJointTicket.rd u (RFJointDestinationISA.format u)<>0 ->
 (forall issue f pkt n src,RFJointPCOrigin.packet older issue f pkt n src ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear true pkt) ->
 RFJointCycle.all_before old (w::d::older) ->
 RFJointLoadIdle.always choices inputs ->
 request e u w (d::older) -> RFLoads.accepts e u w (d::older).
Proof.
 move=> Run Init Seq Log Live Fire Owner Hit NZ Clear Prior Idle [op [Sel Time]].
 have [Unit Tag]:=RFJointLoadSlot.decoded choices inputs start xs states u w d older e op Init Log Live NZ Sel Clear.
 have [p [prev [a [s0 [b [s1 [c [v [wv [uv [X [W [U _]]]]]]]]]]]]]:=
   RFJointThree.window _ _ _ _ _ _ _ _ _ _ Seq Log.
 have FU:Store.acc 8279%num w=from_nat 3 (code LsuLane).
 { have Cap:=RFPortJointUnitCapture.RFPortJointUnitCapture.unit_at_wb v wv ltac:(rewrite -X;exact Fire).
   by rewrite W Cap -X Unit. }
 have [[k Kind] [sent [pre [ys [Eq [Grant [Held [Still GrantSrc]]]]]]]]:=Time.
 subst older.
 have All:=RFJointLoadIdle.every _ _ _ _ _ _ Idle Init Log rest Seq.
 have Here:=List.Forall_inv_tail (List.Forall_inv_tail All).
 have State:=List.Forall_inv Here. have State0:=List.Forall_inv (List.Forall_inv_tail Here).
 have Operands:RFLoadLow.operands op u sent.
 { case:(category _ _ Kind)=> [Normal|[sp Eq]].
   - have Offset:=RFJointLoadActual.immediate choices inputs start xs states u w d sent (pre::ys) e op
         Init Log Live NZ Sel Clear Normal Held.
     have Access:=RFJointLoadGrant.granted choices inputs start xs states u w d sent (pre::ys) e op
         Init Log Live NZ Sel Clear Normal Held Hit GrantSrc.
     exact (RFJointLoadBase.derived old Valid choices _ start xs states u w [::d] sent (pre::ys) op
       Init Log Prior Normal Access Offset State0).
   - rewrite Eq in Sel |- *.
     have Offset:=RFJointCompressedActual.immediate choices inputs start xs states u w d sent (pre::ys) e sp
         Init Log Live NZ Sel Held.
     have Access:=RFJointCompressedGrant.granted choices inputs start xs states u w d sent (pre::ys) e sp
         Init Log Live NZ Sel Clear Held Hit GrantSrc.
     have Source:=RFJointLoadPair.low_base old Valid choices _ start xs states u w [::d] sent (pre::ys) sp
       Init Log Prior Access.
     rewrite pair in Source. exact (conj State0 (conj Source Offset)). }
 have [p0 [st1 [i0 [v0 [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q0 [st0 [j0 [w0 [Mid _]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [StallA StallB]:=RFJointWaitHistory.two _ _ _ _ _ _ _ _ Mid Fire Held Still.
 have Wait:quiet [::w;d].
 { constructor;first exact (RFJointLoadQuiet.stall _ _ _ _ _ _ _ _ Tail StallA).
   constructor;first exact (RFJointLoadQuiet.stall _ _ _ _ _ _ _ _ Mid StallB). constructor. }
 have [Pop [Sent Kept]]:=dequeue choices _ start inputs result Init Run xs states u [::w;d] sent (pre::ys) rest e
     op Seq Log Sel Grant Wait.
 have Saved:=List.Forall_inv (List.Forall_inv_tail Kept).
 have Before:RFLoadBuffered.holds [::w] by constructor;[exact (List.Forall_inv Kept)|constructor].
 apply (RFLoadHistory.checked _ _ _ _ _ _ _ _ Log).
 apply (RFLoadHistory.commit _ _ _ _ op d [::] (sent::pre::ys) Sel Hit Logic.eq_refl Owner FU State Tag Pop Before).
 rewrite /RFLoadHistory.schedule Kind. exists sent,(pre::ys).
 exact (conj Logic.eq_refl (conj Sent (conj Saved Operands))).
Qed.
Print Assumptions measured.
End RFJointAllNarrow.
