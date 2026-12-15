From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require WordAddCaptureCausality WordAddEXCaptureCausality ReferenceRFEventReads CheckerPastWritebackDirectBefore EXTokenHistoryValidity EXFunctionHistoryRaw WBUControlFields CSRResetBubbles.
Module WordAddLedgerCaptureCause.






Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem reference_selected_wb_fu_origin choices k older i0 s0 i1 s1 i2 s2 tokens stores
 (ex:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (wb:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (reference:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2)owner op:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc(NutProof.WordAddCaptureCausality.WordAddCaptureCausality.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 exists enqueue source,
 enqueue<owner /\DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 NutProof.WordAddCaptureCausality.WordAddCaptureCausality.pattern op(Store.acc 3388%num source) /\
 Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store wb)=(if is_zero(Store.acc 50659%num source)then from_nat 3 0 else from_nat 3 3) /\
 (Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store wb)=from_nat 3 0 <->NutProof.WordAddCaptureCausality.WordAddCaptureCausality.frontend_clear source).
Proof.
 move=>History Slot Active.
 have Pattern:=NutProof.WordAddCaptureCausality.WordAddCaptureCausality.selected_pattern choices _ _ _ _ _ _ _ _ _ _ ex wb reference op Active.
 have[issue[enqueue[source[At[Earlier[Capture[Raw[EXFU[EXFunction FaultWEN]]]]]]]]]:=NutProof.WordAddEXCaptureCausality.WordAddEXCaptureCausality.same_owner_controls choices k s0 tokens stores older i0 ex owner op History Slot Pattern.
 have[Valid _]:=NutProof.WordAddCaptureCausality.WordAddCaptureCausality.active_fields reference op Active.
 have Enc:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices _ _ _ _ _ _ _ _ _ _ ex wb reference.
 have Consume:is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex))=false.
 { case E:(is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex)));last reflexivity.
   rewrite Enc E /= !andbF in Valid. discriminate Valid. }
 have[WBFU _]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 ex wb Consume.
 have Fitted:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex))=Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex).
 { rewrite EXFU. case:(is_zero(Store.acc 50659%num source));reflexivity. }
 rewrite Fitted in WBFU.
 have Saved:=Capture.
 destruct Capture as[o[i[s[origins[capture[Prefix[Same Event]]]]]]]. subst source.
 have[_[_[Clear _]]]:=NutProof.WordAddCaptureCausality.WordAddCaptureCausality.capture_controls capture op Raw.
 exists enqueue,(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture).
 split;first exact Earlier. split;first exact Saved. split;first exact Raw.
 split;first exact(Logic.eq_trans WBFU EXFU).
 rewrite WBFU EXFU -Clear.
 case:(is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture)));split;move=>Same;try reflexivity;discriminate Same.
Qed.
Theorem selected_capture_fu choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)op:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(NutProof.WordAddCaptureCausality.WordAddCaptureCausality.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 exists owner enqueue source,
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner /\
 enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 NutProof.WordAddCaptureCausality.WordAddCaptureCausality.pattern op(Store.acc 3388%num source) /\
 Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=
 (if is_zero(Store.acc 50659%num source)then from_nat 3 0 else from_nat 3 3) /\
 (Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 0 <->NutProof.WordAddCaptureCausality.WordAddCaptureCausality.frontend_clear source).
Proof.
 move=>Evaluate Active.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have CurrentHistory:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k.+1 s1 _ _ _ Later.
 have[Valid _]:=NutProof.WordAddCaptureCausality.WordAddCaptureCausality.active_fields after op Active.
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
 reference_selected_wb_fu_origin choices cycle previous a0 t0 a1 s0 i1 s1 slots origin ex_view mid_view after owner op Past EXSlot Active.
 have SameStore:NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store mid_view by unfold NutProof.ActualRegisterLane.ActualRegisterLane.lane_store;rewrite SameBefore.
 exists owner,enqueue,source.
 split;first exact Slot. split;first exact Earlier. split;first exact Capture. split;first exact Pattern.
 rewrite SameStore. exact(conj FU Clear).
Qed.
End WordAddLedgerCaptureCause.
