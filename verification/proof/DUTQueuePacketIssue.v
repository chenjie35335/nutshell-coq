From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTQueuePacketSelection DUTQueuePacketIssueBindings DUTQueueInstructionLink.
Module DUTQueuePacketIssue.
Import DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.
Lemma issue_types {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) field :
 List.In field fields ->
 TE.vtyp (DUTQueuePacketIssueBindings.DUTQueuePacketIssueBindings.wire field)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint (width field) /\
 TE.vtyp (DUTQueuePacketIssueBindings.DUTQueuePacketIssueBindings.issue field)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint (width field).
Proof.
 intros Field. split; apply DUTQueuePacketIssueBindings.DUTQueuePacketIssueBindings.field_type;
 cbn [fields iota List.In] in Field;
 repeat destruct Field as [Eq|Field]; try contradiction; subst field;
 vm_compute; tauto.
Qed.
Lemma selected_issue_field {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) field slot :
 List.In field fields -> slot < 4 ->
 Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 slot ->
 Store.acc (DUTQueuePacketIssueBindings.DUTQueuePacketIssueBindings.issue field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit (Fuint (width field))
 (Store.acc (source field slot) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Field Slot Tail.
 have [OutputType Output]:=DUTQueuePacketSelection.DUTQueuePacketSelection.selected_field view field slot Field Slot Tail.
 have [WireType IssueType]:=issue_types view field Field.
 have Node := DUTQueuePacketIssueBindings.DUTQueuePacketIssueBindings.statement_pending field _ Field
 (List.in_eq _ _).
 have [_ [word [Value Sink]]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view
 (DUTQueuePacketIssueBindings.DUTQueuePacketIssueBindings.alias field) (@Eref VarOrder.T (output field)) Node.
 change (Some (Store.acc (output field) (ActualRegisterLane.ActualRegisterLane.lane_store view))=Some word) in Value.
 have Equal:=Some_inj Value. subst word.
 cbn [LoFirrtl.type_of_fexpr] in Sink. rewrite OutputType in Sink.
 have W : Store.acc (DUTQueuePacketIssueBindings.DUTQueuePacketIssueBindings.wire field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint (width field))
 (Store.acc (DUTQueuePacketIssueBindings.DUTQueuePacketIssueBindings.alias field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection; last exact WireType.
   apply (DUTQueuePacketIssueBindings.DUTQueuePacketIssueBindings.statement_pending field); first exact Field.
   right. left. reflexivity. }
 have I : Store.acc (DUTQueuePacketIssueBindings.DUTQueuePacketIssueBindings.issue field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint (width field))
 (Store.acc (DUTQueuePacketIssueBindings.DUTQueuePacketIssueBindings.wire field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection; last exact IssueType.
   apply (DUTQueuePacketIssueBindings.DUTQueuePacketIssueBindings.statement_pending field); first exact Field.
   right. right. left. reflexivity. }
 rewrite I W Sink Output !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 reflexivity.
Qed.
Theorem actual_issue_packet choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 exists slot, slot < 4 /\
 Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 slot /\
 forall field, List.In field fields ->
 Store.acc (DUTQueuePacketIssueBindings.DUTQueuePacketIssueBindings.issue field)
 (ActualRegisterLane.ActualRegisterLane.lane_store after)=
 LoCircuit.LoCircuit.fit (Fuint (width field))
 (Store.acc (source field slot) (ActualRegisterLane.ActualRegisterLane.lane_store after)).
Proof.
 have [Bound Encoding]:=DUTQueuePacketIndex.DUTQueuePacketIndex.actual_tail_index
 choices first_phase phase older first_inputs middle inputs states before after.
 eexists. split; first exact Bound. split; first exact Encoding.
 intros field Field. exact (selected_issue_field after field _ Field Bound Encoding).
Qed.
Print Assumptions selected_issue_field.
Print Assumptions actual_issue_packet.
Definition actual_input field : VarOrder.T :=
 if field == 0 then (8378%num) else DUTQueuePacketIssueBindings.DUTQueuePacketIssueBindings.issue field.
Theorem actual_packet_inputs choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 exists slot, slot < 4 /\
 Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 slot /\
 forall field, List.In field fields ->
 Store.acc (actual_input field) (ActualRegisterLane.ActualRegisterLane.lane_store after)=
 LoCircuit.LoCircuit.fit (Fuint (width field))
 (Store.acc (source field slot) (ActualRegisterLane.ActualRegisterLane.lane_store after)).
Proof.
 have [slot [Bound [Encoding Values]]]:=actual_issue_packet
 choices first_phase phase older first_inputs middle inputs states before after.
 exists slot. split; first exact Bound. split; first exact Encoding.
 intros field Field. unfold actual_input. case: ifP=>[/eqP Zero|Nonzero].
 - subst field. have Value:=Values 0 Field.
   change (Store.acc (8142%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)=
     LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (source 0 slot) (ActualRegisterLane.ActualRegisterLane.lane_store after))) in Value.
   rewrite (DUTQueueInstructionLink.DUTQueueInstructionLink.instruction_link after) Value ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
   reflexivity.
 - exact (Values field Field).
Qed.
Print Assumptions actual_packet_inputs.
End DUTQueuePacketIssue.
