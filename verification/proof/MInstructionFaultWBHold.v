From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MInstructionFaultWriteIntent MInstructionLedgerFUCause CheckerPastWritebackDirectBefore WBIssueStoreOrigin CheckerBitwiseWritebackDestination EffectiveWriteIntent EffectiveWriteIntentBindings RFPendingEffect DUTRFSharedMetadata WBUControlFields.
Module MInstructionFaultWBHold.







Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem ex_raw_disabled {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 7963%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 41698%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Raw.
 have[effective Effective]:=NutProof.EffectiveWriteIntent.EffectiveWriteIntent.node_bit view 41698%num
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 41785%num)(@Eref VarOrder.T 41784%num))
 ltac:(apply NutProof.EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_pending;cbn[NutProof.EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_statements List.In];tauto)
 ltac:(apply NutProof.EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.target_type;cbn[NutProof.EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.targets List.In];tauto).
 destruct effective;last exact Effective.
 have Contradiction:=NutProof.EffectiveWriteIntent.EffectiveWriteIntent.ex_effective_implies_raw view Effective.
 rewrite Raw in Contradiction. discriminate Contradiction.
Qed.
Theorem disabled_wb_rf_transition {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 8029%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 forall p,List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) then
 firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) else from_nat 64 0.
Proof.
 move=>Disabled p Member.
 rewrite(RFPendingEffect.RFPendingEffect.actual_next p view Member).
 unfold RFPendingEffect.RFPendingEffect.next_value.
 have Enable:NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_enable p=8029%num.
 { unfold DUTRFSharedMetadata.DUTRFSharedMetadata.lanes in Member.
   apply List.in_map_iff in Member as[iw[Same In]]. subst p.
   destruct iw. reflexivity. }
 rewrite Enable Disabled. reflexivity.
Qed.
(* The prior EX/WB views and owner are recovered from the actual ledger.
   The capture remains existentially tied to that owner's recorded packet.
   No normal-FU premise or reset/flush suppression is introduced. *)
Theorem selected_fault_wb_hold choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)op:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 exists owner issue enqueue source,
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner /\
 stores owner=Some issue /\ enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 Store.acc 8378%num issue=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source) /\
 (is_zero(Store.acc 50659%num source)=false ->
  Store.acc 8332%num issue=zeros 5 /\
  Store.acc 8333%num issue=[::false] /\
  Store.acc 8336%num issue=from_nat 7 0 /\
  Store.acc 7875%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] /\
  Store.acc 8029%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] /\
  forall p,List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
  Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before))=
  if is_zero(Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then
  firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))else from_nat 64 0).
Proof.
 move=>Evaluate Active.
 have[owner[enq[src[Slot Other]]]]:=MInstructionLedgerFUCause.MInstructionLedgerFUCause.selected_capture_fu choices k older i0 s0 i1 s1 tokens stores events Ledger before after op Evaluate Active.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have[cycle[previous[a0[t0[a1[slots[origin[ex_view[mid_view[EvalMiddle[SameBefore[Cycle[Past[EXSlot[Preserve[MidHistory[WBSlot[CurrentWB IgnoredALUData]]]]]]]]]]]]]]]]]]:=CheckerPastWritebackDirectBefore.CheckerPastWritebackDirectBefore.checker_writeback_direct_before choices k older i0 s0 i1 s1 tokens stores History before after owner Evaluate Slot.
 have[issue At]:=WBIssueStoreOrigin.WBIssueStoreOrigin.wb_has_recorded_issue_store choices k s0 tokens stores History owner CurrentWB.
 have PastAt:origin owner=Some issue by rewrite -Preserve.
 have[enqueue[source[Earlier[Capture[Word FaultControls]]]]]:=MInstructionFaultWriteIntent.MInstructionFaultWriteIntent.same_owner_fault_controls choices cycle t0 slots origin previous a0 ex_view owner issue Past EXSlot PastAt.
 exists owner,issue,enqueue,source.
 split;first exact Slot. split;first exact At. split;first exact Earlier. split;first exact Capture. split;first exact Word.
 move=>Fault. have[RD[WEN[Function Raw]]]:=FaultControls Fault.
 have Effective:=ex_raw_disabled ex_view Raw.
 have Capturing:=CheckerBitwiseWritebackDestination.CheckerBitwiseWritebackDestination.wb_capture_active _ _ _ _ WBSlot.
 have[_[_ Payload]]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)previous a0 t0 a1 s0 ex_view mid_view Capturing.
 have SameStore:NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store mid_view by unfold NutProof.ActualRegisterLane.ActualRegisterLane.lane_store;rewrite SameBefore.
 have WB:Store.acc 7875%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false].
 { rewrite SameStore Payload Effective. reflexivity. }
 have Disabled:Store.acc 8029%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false].
 { rewrite(NutProof.EffectiveWriteIntent.EffectiveWriteIntent.wb_qualified_write before)WB. reflexivity. }
 exact(conj RD(conj WEN(conj Function(conj WB(conj Disabled(disabled_wb_rf_transition before Disabled)))))).
Qed.
End MInstructionFaultWBHold.
