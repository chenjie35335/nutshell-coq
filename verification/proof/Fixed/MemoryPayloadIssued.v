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
From NutFixed Require Import RFPortRun CheckerRows CheckerRoutes CheckerWiring.
From NutFixed Require Import RFPortObservation RFPortProduct RFPortStorage RFPortLoadHistoryIssue
 CSRPortIssueRegisters CSRPortIssueCapture MemoryDataRequest MemoryWidthHistory
 TLBWalkLink TLBAddressJoint TLBAddressPath TLBAddressFields TLBReadMuxGeneral TLBPairedQueue.
From NutFixed Require Import MemoryPayloadWalkStep RFPortJointTokenHistory RFPortJointPageToken RFPortJointHitPins RFPortJointBusyHistory RFPortJointBusyOrigin RFPortJointBusyStep RFPortJointWindow LSUIdleHistory LSUResponseRegister.
From NutFixed Require Import MemoryPayloadWalk RFPortCSRHistory CSRPortQueueRead CSRPortQueuePush
 CSRPortLoggedUnit CSRPortEventTrace CSRPortHistoryExtras.
Module MemoryPayloadIssued.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFObservation
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MemoryPayloadWalkStep RFJointBusyOrigin
 LoRunPrefixSamples.LoRunPrefixSamples CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortIssueRegisters.CSRPortIssueRegisters CSRPortIssueCapture.CSRPortIssueCapture.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation origin:=CSRPortEventTrace.CSRPortEventTrace.origin.
Definition operands past:=match RFCSRIssue.issued past,origin past with
 | Some issue,Some(pkt,p)=> C.fit (Fuint 64) (LoFirrtl.addB_ext
   (C.fit (Fuint 64) (Store.acc 8926%num issue)) (C.fit (Fuint 64) (decoded Immediate p pkt)))
 | _,_=>zeros 64 end.
Definition captured past:=exists issue pkt p,RFCSRIssue.issued past=Some issue /\ origin past=Some(pkt,p).
Section History.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Clear:RFJointBusyHistory.no_abort choices inputs start.
Theorem actual xs final r past rest:
 logged choices start xs final (r::past) ->samples inputs=xs++rest ->visible r ->
 captured past /\ MemoryPayloadWalk.address r=operands past.
Proof.
 move=> Log Split Active.
 have [q [before [j [v [Old [X [D Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 subst xs r.
 have Full:samples inputs=q++j::rest by rewrite Split -cats1 -catA.
 have Exec:=MemoryWidthHistory.execute _ _ _ _ _ Old.
 have Pend:pending (lane_store v).
 { unfold pending. rewrite (RFJointTokenHistory.translating choices _ start Init _ _ _ _ _ v Exec (proj1 Active) (proj2 Active)). discriminate. }
 have [_ LSU]:=RFJointBusyHistory.seen choices inputs start Init Along Clear q (j::rest) _ _ _ _ v Full Exec Pend.
 have Live:held Unit (lane_store v)<>zeros 3.
 { change (Store.acc 8367%num (lane_store v)<>zeros 3). rewrite LSU. discriminate. }
 have [_ [issue [_ [f [pkt [p [_ [Issued [Push Pos]]]]]]]]]:=
   CSRPortLoggedUnit.CSRPortLoggedUnit.origin _ _ _ _ _ _ Init Old _ _ _ v Live.
 have Present:origin past=Some(pkt,p).
 { unfold CSRPortEventTrace.CSRPortEventTrace.origin.
   by rewrite Issued (CSRPortEventTrace.CSRPortEventTrace.positioned _ _ Pos) Push. }
 split;first exact (ex_intro _ issue (ex_intro _ pkt (ex_intro _ p (conj Issued Present)))).
 have Fields:=RFLoadDispatch.fields choices start _ _ _ _ _ Issued Push Pos _ _ Old Immediate.
 have Base:Store.acc 8356%num (lane_store v)=C.fit (Fuint 64) (Store.acc 8926%num issue):=
   RFCSRIssue.history choices start _ _ Issued _ _ _ _ _ v Old Left.
 have Offset:=RFLoadIssue.history choices start _ _ Issued _ _ _ _ _ v Old.
 change (Store.acc 8488%num issue=decoded Immediate p pkt) in Fields.
 by rewrite /MemoryPayloadWalk.address Base Offset /RFLoadIssue.fresh Fields /operands Present Issued.
Qed.
End History.
Print Assumptions actual.
End MemoryPayloadIssued.
