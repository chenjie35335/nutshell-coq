From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require CheckerCAndiReadEnable CheckerCAndiJointWritebackViews RFPhaseDirectReadBridge CheckerCAndiReadAgreement CheckerCAndiRegisterIndices CheckerCAndiImmediateOperand ReferenceCAndiImmediate ReferenceCAndiInstruction.
Module CheckerCAndiEnabledPrefixReads.




Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Local Opaque NutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
(* Only the same-ledger preceding RF relation is required. No universal
   relation over all earlier histories or operand equality is assumed. *)
Theorem enabled_reads choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner f:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 DUTCAndiControl.DUTCAndiControl.supported f=true ->
 is_zero(Store.acc 25830%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 (is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 exists issue enqueue source,
 EXFunctionHistory.EXFunctionHistory.record_issue k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some issue /\
 enqueue<owner /\DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 (Store.acc 8333%num issue=[::true] ->CheckerCAndiJointWritebackViews.CheckerCAndiJointWritebackViews.operands_match f issue(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)).
Proof.
 move=>Evaluate Slot Ordinary Active IH.
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k.+1 s1 _ _ _ Later.
 have[issue[At Reads]]:=RFPhaseDirectReadBridge.RFPhaseDirectReadBridge.reads_from_before choices k older i0 s0 i1 s1 tokens stores events Ledger before after owner Evaluate Slot IH.
 have[other[enqueue[source[ex1[wb1[ex2[wb2[OtherAt[Earlier[Capture[Word[Flags[Writer1[Writer2[Enable Fields]]]]]]]]]]]]]]]:=CheckerCAndiReadEnable.CheckerCAndiReadEnable.same_owner_enabled_fields choices k.+1 s1 _ _ History after owner f Slot Ordinary Active.
 rewrite At in OtherAt. injection OtherAt as Same. subst other.
 exists issue,enqueue,source. split;first exact At. split;first exact Earlier. split;first exact Capture.
 move=>Write.
 have Normal:is_zero(Store.acc 50659%num source)=true.
 { rewrite Write in Enable. destruct(is_zero(Store.acc 50659%num source));first reflexivity. discriminate Enable. }
 have[K1[K2[Index1 Index2]]]:=Fields Normal.
 have LRef:=CheckerCAndiReadAgreement.CheckerCAndiReadAgreement.compressed_read after Active.
 have Pattern:=ReferenceCAndiInstruction.ReferenceCAndiInstruction.actual_pattern after Active.
 have[third[enqueue3[source3[At3[_[_[_[_[_[_[_ Imm]]]]]]]]]]]:=CheckerCAndiImmediateOperand.CheckerCAndiImmediateOperand.same_owner_immediate_operand choices k.+1 s1 _ _ History after owner Slot Pattern.
 rewrite At in At3. injection At3 as Same3. subst third.
 have RRef:=ReferenceCAndiImmediate.ReferenceCAndiImmediate.actual_immediate after Active.
 have LRead:=Reads false K1.
 change(Store.acc 8326%num issue=Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 8099%num issue)))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))in LRead.
 rewrite Index1 in LRead. split.
 - rewrite LRead LRef ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
 - rewrite Imm RRef. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width.
   unfold DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_li,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_li_payload.
   by rewrite size_sext size_cat !size_extract.
Qed.
Print Assumptions enabled_reads.
End CheckerCAndiEnabledPrefixReads.
