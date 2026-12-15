From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require EXIssuePayloadHistory EXFunctionFUHistory EXFunctionIssueWitness EXFunctionPacketOrigin
 DUTQueueFUInput ALUWritebackPipelineContracts IMStrictCheckerOwnerWindow EXMemoryReportExecutionAncestorFacts.
From NutProof Require IMCExceptionFaultAddressWire.
Module IMCExceptionFaultAddressIssue.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Import IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque TE.vtyp Store.acc.

Definition operands (issue:Store.t) := low 39
 (LoFirrtl.addB_ext (low 64(Store.acc 8326%num issue))(low 64(Store.acc 8323%num issue))).

Section Actual.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (initial:LoCircuit.LoCircuit.circuit_state) (whole:seq (seq (VarOrder.T*bits))).
Local Notation adjacent := (link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole).

(* Only the EX slot and the two actual pipeline links are used here.
   A rejected request produces no memory-report queue entry. *)
Theorem from_issue (ex before after:point choices) owner :
 adjacent ex before -> adjacent before after ->
 EXFunctionHistory.EXFunctionHistory.origin_history choices (cycle choices ex) (states choices ex)
   (tokens choices ex) (stores choices ex) ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token (tokens choices after)=Some owner ->
 Store.acc 44938%num(lane_store (actual choices ex))=zeros 3 ->
 Store.acc 7967%num(lane_store (actual choices ex))=from_nat 3 1 ->
 exists issue,stores choices after owner=Some issue /\ Store.acc 8337%num issue=from_nat 3 1 /\
 low 39 (Store.acc 43615%num(lane_store (actual choices ex)))=operands issue.
Proof.
 move=>L0 L1 Origin Slot Idle FU.
 rewrite (checker_tokens _ _ _ _ _ L1) (wb_tokens _ _ _ _ _ L0) in Slot.
 case:(is_zero(Store.acc 7922%num(lane_store(actual choices before)))) in Slot;last discriminate Slot.
 case:(is_zero(Store.acc 1297%num(lane_store(actual choices ex))) &&
       is_zero(Store.acc 8320%num(lane_store(actual choices ex))) &&
       ~~is_zero(Store.acc 8256%num(lane_store(actual choices ex)))) in Slot;last discriminate Slot.
 have [_ [_ [Bound _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order
   _ _ _ _ (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ Origin).
 rewrite Slot in Bound. change(Nat.lt owner (cycle choices ex)) in Bound.
 have Later:Nat.lt owner (cycle choices before).
 { rewrite (link_cycle _ _ _ _ _ _ L0). lia. }
 have [issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store
   _ _ _ _ _ Origin owner Slot.
 exists issue. split.
 - by rewrite (link_preserves_older_issue _ _ _ _ _ _ _ L1 Later)
     (link_preserves_older_issue _ _ _ _ _ _ _ L0 Bound).
 - split.
   + have SameFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu
       _ _ _ _ _ Origin _ (view_root(actual choices ex)) owner Slot.
     rewrite At in SameFU.
     change(Store.acc 7967%num(lane_store(actual choices ex))=
      LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue))in SameFU.
     have [_ [_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources _ _ _ _ _ Origin.
     have [older [inputs [past [prior [view [_ [Same _]]]]]]]:=Witness owner issue At.
     rewrite FU in SameFU. rewrite Same (DUTQueueFUInput.DUTQueueFUInput.function_input view) in SameFU |- *.
     rewrite ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in SameFU.
     symmetry. exact SameFU.
   + have Src:=EXIssuePayloadHistory.EXIssuePayloadHistory.same_issue_history_payload
       _ _ _ _ _ Origin _ (view_root(actual choices ex)) 2(erefl true)owner Slot.
     have Imm:=EXIssuePayloadHistory.EXIssuePayloadHistory.same_issue_history_payload
       _ _ _ _ _ Origin _ (view_root(actual choices ex)) 1(erefl true)owner Slot.
     rewrite At in Src,Imm.
     change(Store.acc 7574%num(lane_store(actual choices ex))=
       LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8326%num issue))in Src.
     change(Store.acc 7570%num(lane_store(actual choices ex))=
       LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8323%num issue))in Imm.
     by rewrite (IMCExceptionFaultAddressWire.IMCExceptionFaultAddressWire.idle (actual choices ex) Idle)
       Src Imm !fit_uint_low !(low_low _ (leqnn 64)).
Qed.
End Actual.
End IMCExceptionFaultAddressIssue.
