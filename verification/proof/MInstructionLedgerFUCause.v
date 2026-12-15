From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MInstructionReferenceFUCause MInstructionCaptureFUCause ReferenceRFEventReads CheckerPastWritebackDirectBefore EXTokenHistoryValidity EXFunctionHistoryRaw ReferenceMInstructionFields.
Module MInstructionLedgerFUCause.







Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
(* Ledger already starts at the original initialization and follows actual
   successful evaluations. Owner, EX predecessor and origin history below
   are reconstructed from that same ledger; none is a caller condition. *)
Theorem selected_capture_fu choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)op:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 exists owner enqueue source,
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner /\
 enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op(Store.acc 3388%num source) /\
 Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=
 (if is_zero(Store.acc 50659%num source)then from_nat 3 2 else from_nat 3 3) /\
 (Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 2 <->NutProof.MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear source).
Proof.
 move=>Evaluate Active.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have CurrentHistory:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k.+1 s1 _ _ _ Later.
 have[Valid _]:=NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.active_instruction after op Active.
 have[_[_ Slots]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k.+1 s1 _
 (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k.+1 s1 _ _ CurrentHistory)_(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root after).
 have Owner:exists owner,NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner.
 { case Slot:(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens))=>[owner|];first by exists owner.
   rewrite Slot /NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied /NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.active Valid in Slots. discriminate Slots. }
 destruct Owner as[owner Slot].
 have[cycle[previous[a0[t0[a1[slots[origin[ex_view[mid_view[EvalMiddle[SameBefore[Cycle[Past[EXSlot[Preserve[MidHistory[WBSlot[CurrentWB IgnoredALUData]]]]]]]]]]]]]]]]]]:=
 CheckerPastWritebackDirectBefore.CheckerPastWritebackDirectBefore.checker_writeback_direct_before choices k older i0 s0 i1 s1 tokens stores History before after owner Evaluate Slot.
 subst k.
 have[enqueue[source[Earlier[Capture[Pattern[FU Clear]]]]]]:=
 NutProof.MInstructionReferenceFUCause.MInstructionReferenceFUCause.reference_selected_wb_fu_origin choices cycle previous a0 t0 a1 s0 i1 s1 slots origin ex_view mid_view after owner op Past EXSlot Active.
 have SameStore:NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store mid_view by unfold NutProof.ActualRegisterLane.ActualRegisterLane.lane_store;rewrite SameBefore.
 exists owner,enqueue,source.
 split;first exact Slot. split;first exact Earlier. split;first exact Capture. split;first exact Pattern.
 rewrite SameStore. exact(conj FU Clear).
Qed.
(* The normal and fault-substituted cases are both retained. This is an
   exact local causal classification, not a proof that every selected M
   instruction belongs to the normal branch or a final minimal assume. *)
Theorem selected_capture_cases choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)op:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 exists owner enqueue source,
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner /\
 enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op(Store.acc 3388%num source) /\
 ((Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 2 /\NutProof.MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear source) \/
 (Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 3 /\~NutProof.MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear source)).
Proof.
 move=>Evaluate Active.
 have[owner[enqueue[source[Slot[Earlier[Capture[Pattern[Value Cause]]]]]]]]:=
 selected_capture_fu choices k older i0 s0 i1 s1 tokens stores events Ledger before after op Evaluate Active.
 exists owner,enqueue,source.
 split;first exact Slot. split;first exact Earlier. split;first exact Capture. split;first exact Pattern.
 case Clear:(is_zero(Store.acc 50659%num source))in Value.
 - left. split;first exact Value. exact(proj1 Cause Value).
 - right. split;first exact Value. move=>Normal.
   have Two:=proj2 Cause Normal. rewrite Value in Two. discriminate Two.
Qed.
Print Assumptions selected_capture_fu.
Print Assumptions selected_capture_cases.
End MInstructionLedgerFUCause.
