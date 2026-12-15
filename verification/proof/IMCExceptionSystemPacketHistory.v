From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require EXFunctionPacketOrigin EXFunctionIssueWitness EXFunctionHistoryRaw EXFunctionJointHistory
 DUTQueueIssueOrigin DUTQueueNoSecondCapture DUTQueueFUFunctionOriginIssue DUTQueueFunctionOriginIssue
 DUTQueuePayloadOriginIssue DUTQueuePacketIssue CSRExceptionCapturedPayload CSRExceptionEXHistory
 EXFunctionFUHistory CSRSelectedImmediateHistory IssuePacketPCOwnerChain.
From NutProof Require IMCExceptionSystemOwner.
Module IMCExceptionSystemPacketHistory.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionSystemOwner.IMCExceptionSystemOwner.
Local Opaque Store.acc TE.vtyp.

(* Every link below starts at one physical queue position on one issue edge.
   In particular the selected immediate and the exception fields are never
   obtained from independently chosen capture witnesses. *)
Definition packet (source d:Store.t) :=
 Store.acc 7678%num d=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 3388%num source) /\
 same_operand source d /\
 forall field, field<16 ->
 field_link source d field (CSRExceptionEXHistory.CSRExceptionEXHistory.sink field).

Lemma call_fields source d :
 packet source d -> ecall_fields source d.
Proof.
 move=> [_ [_ Fields]].
 exact (conj (Fields 15 Logic.eq_refl)
   (conj (Fields 13 Logic.eq_refl) (conj (Fields 14 Logic.eq_refl)
     (conj (Fields 3 Logic.eq_refl) (Fields 12 Logic.eq_refl))))).
Qed.

Lemma issue_packet {choices k previous inputs states last older issue_inputs past}
 (ex:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states) tokens stores owner
 (issue:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle last) older issue_inputs past) origins :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 stores owner=Some (lane_store issue) ->
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices last past origins ->
 is_zero (Store.acc 8324%num(lane_store issue))=false ->
 exists id source position,
 origins position=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket id false source /\
 Store.acc 7676%num (lane_store ex)=low 39 (Store.acc 3387%num source) /\
 id<last /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices id false source /\
 packet source (lane_store ex).
Proof.
 move=>Origin Slot At Past Issued.
 have [position [Bound [Index [Word [Function FU]]]]]:=
   DUTQueueFUFunctionOriginIssue.DUTQueueFUFunctionOriginIssue.same_origin_instruction_function_fu
     choices last older issue_inputs past origins issue Past.
 have Tail:to_nat (Store.acc 312%num (lane_store issue))=position
   by rewrite Index; exact (@to_nat_from_nat_bounded 2 position Bound).
 have [id [second [source [Source [Earlier Capture]]]]]:=
   DUTQueueIssueOrigin.DUTQueueIssueOrigin.issue_has_input_capture
     choices last older issue_inputs past origins issue Past Issued.
 rewrite Tail in Source.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Capture.
 subst second.
 rewrite Source in Word,Function,FU.
 change (Store.acc 8378%num (lane_store issue)=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 3388%num source)) in Word.
 change (Store.acc 8336%num (lane_store issue)=LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc 3346%num source)) in Function.
 change (Store.acc 8337%num (lane_store issue)=LoCircuit.LoCircuit.fit (Fuint 3) (Store.acc 3347%num source)) in FU.
 have Payload:=CSRExceptionCapturedPayload.CSRExceptionCapturedPayload.actual_captured_fields
    choices last older issue_inputs past origins issue position id false source Past Bound Index Source.
 have [Packets _]:=DUTQueueFunctionOriginIssue.DUTQueueFunctionOriginIssue.history_packet_state
    choices last past origins Past _ (view_root issue).
 have Kind:=DUTQueuePacketIssue.DUTQueuePacketIssue.selected_issue_field issue 4 position
   ltac:(unfold DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.fields;cbn[iota List.In];tauto)
   Bound Index.
 rewrite (Packets position 4 Bound Logic.eq_refl) Source in Kind.
 change (Store.acc 8102%num (lane_store issue)=LoCircuit.LoCircuit.fit (Fuint 1) (LoCircuit.LoCircuit.fit (Fuint 1)
   (Store.acc 3348%num source))) in Kind.
 rewrite fit_idempotent in Kind.
 have Imm:=DUTQueuePayloadOriginIssue.DUTQueuePayloadOriginIssue.history_issue_payload
   choices last older issue_inputs past origins issue 1 Past Logic.eq_refl.
 rewrite Tail Source in Imm.
 change (Store.acc 8088%num (lane_store issue)=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 3333%num source)) in Imm.
 have [words [Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection
   choices k states tokens stores Origin.
 have [Instructions _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence
   choices k states tokens words Words _ (view_root ex).
 have CurrentWord:=Instructions owner Slot.
 rewrite (Projection owner) At in CurrentWord.
 have [_ CurrentFn]:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_raw_functions
   choices k states tokens stores Origin _ (view_root ex) owner Slot.
 have CurrentFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu
   choices k states tokens stores Origin _ (view_root ex) owner Slot.
 rewrite At in CurrentFn,CurrentFU.
 cbn [EXFunctionHistory.EXFunctionHistory.field_value] in CurrentWord,CurrentFn,CurrentFU.
 have PC:=DUTQueuePayloadOriginIssue.DUTQueuePayloadOriginIssue.history_issue_payload
   choices last older issue_inputs past origins issue 0 Past Logic.eq_refl.
 rewrite Tail Source in PC.
 change (Store.acc 8141%num (lane_store issue)=LoCircuit.LoCircuit.fit (Fuint 39) (Store.acc 3387%num source)) in PC.
 have Carry:=IssuePacketPCOwnerChain.IssuePacketPCOwnerChain.same_owner_ex_pc
   choices k states tokens stores previous inputs ex owner (lane_store issue) Origin Slot At.
 exists id,source,position. split;first exact Source.
 split;first by rewrite Carry PC fit_idempotent fit_uint_low.
 split;first exact Earlier. split;first exact Capture.
 split; first by rewrite CurrentWord Word fit_idempotent.
 split.
 - split;first by rewrite CurrentFU FU fit_idempotent.
   split;first by rewrite (port_function ex) CurrentFn Function fit_idempotent.
   move=> Selected.
   have K:Store.acc 8102%num (lane_store issue)=[::true] by rewrite Kind Selected.
   have Address:=CSRSelectedImmediateHistory.CSRSelectedImmediateHistory.same_owner_immediate
     choices k states tokens stores previous inputs ex owner (lane_store issue) Origin Slot At K.
   by rewrite Address Imm fit_uint_low (low_low _ (Logic.eq_refl true:12<=64)).
 - move=> field Field.
   have Current:=CSRExceptionEXHistory.CSRExceptionEXHistory.same_issue_history_payload
     choices k states tokens stores Origin _ (view_root ex) field Field owner Slot.
   rewrite At in Current.
   cbn [EXFunctionHistory.EXFunctionHistory.field_value CSRExceptionEXHistory.CSRExceptionEXHistory.width] in Current.
   unfold field_link. by rewrite Current (Payload field Field) fit_idempotent.
Qed.

Theorem same_capture {choices k previous inputs states}
 (ex:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states) tokens stores owner :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 exists id source, id<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices id false source /\
 packet source (lane_store ex).
Proof.
 move=> Origin Slot.
 have [issue_store At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store
   choices k states tokens stores Origin owner Slot.
 have [all_origins [_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources
   choices k states tokens stores Origin.
 have [older [issue_inputs [past [origins [issue [Past [Same Issued]]]]]]]:=Witness owner issue_store At.
 subst issue_store.
 have [id [source [_ [_ [_ Result]]]]]:=issue_packet ex tokens stores owner issue origins Origin Slot At Past Issued.
 exists id,source. exact Result.
Qed.
Print Assumptions call_fields.
Print Assumptions issue_packet.
Print Assumptions same_capture.
End IMCExceptionSystemPacketHistory.
