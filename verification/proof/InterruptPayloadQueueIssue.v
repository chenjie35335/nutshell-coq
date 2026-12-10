(* Metadata bundle: fields0..11 are real intrVec11..0; fields12..15 retain exceptionVec3..0 as unused spare lanes. Transport uses the original SAME queue origin/EXFunctionHistory, never a new alignment map. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import InterruptPayloadQueueSelection InterruptPayloadQueueIssueBindings DUTQueueInstructionLink.
Module InterruptPayloadQueueIssue.
Import InterruptPayloadQueueSelectionBindings.InterruptPayloadQueueSelectionBindings.
Lemma issue_types {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) field :
 List.In field fields ->
 TE.vtyp (InterruptPayloadQueueIssueBindings.InterruptPayloadQueueIssueBindings.wire field)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint (width field) /\
 TE.vtyp (InterruptPayloadQueueIssueBindings.InterruptPayloadQueueIssueBindings.issue field)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint (width field).
Proof.
 intros Field. split; apply InterruptPayloadQueueIssueBindings.InterruptPayloadQueueIssueBindings.field_type;
 cbn [fields iota List.In] in Field;
 repeat destruct Field as [Eq|Field]; try contradiction; subst field;
 vm_compute; tauto.
Qed.
Lemma selected_issue_field {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) field slot :
 List.In field fields -> slot < 4 ->
 Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 slot ->
 Store.acc (InterruptPayloadQueueIssueBindings.InterruptPayloadQueueIssueBindings.issue field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit (Fuint (width field))
 (Store.acc (source field slot) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Field Slot Tail.
 have [OutputType Output]:=InterruptPayloadQueueSelection.InterruptPayloadQueueSelection.selected_field view field slot Field Slot Tail.
 have [WireType IssueType]:=issue_types view field Field.
 have Node := InterruptPayloadQueueIssueBindings.InterruptPayloadQueueIssueBindings.statement_pending field _ Field
 (List.in_eq _ _).
 have [_ [word [Value Sink]]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view
 (InterruptPayloadQueueIssueBindings.InterruptPayloadQueueIssueBindings.alias field) (@Eref VarOrder.T (output field)) Node.
 change (Some (Store.acc (output field) (ActualRegisterLane.ActualRegisterLane.lane_store view))=Some word) in Value.
 have Equal:=Some_inj Value. subst word.
 cbn [LoFirrtl.type_of_fexpr] in Sink. rewrite OutputType in Sink.
 have W : Store.acc (InterruptPayloadQueueIssueBindings.InterruptPayloadQueueIssueBindings.wire field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint (width field))
 (Store.acc (InterruptPayloadQueueIssueBindings.InterruptPayloadQueueIssueBindings.alias field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection; last exact WireType.
   apply (InterruptPayloadQueueIssueBindings.InterruptPayloadQueueIssueBindings.statement_pending field); first exact Field.
   right. left. reflexivity. }
 have I : Store.acc (InterruptPayloadQueueIssueBindings.InterruptPayloadQueueIssueBindings.issue field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint (width field))
 (Store.acc (InterruptPayloadQueueIssueBindings.InterruptPayloadQueueIssueBindings.wire field)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection; last exact IssueType.
   apply (InterruptPayloadQueueIssueBindings.InterruptPayloadQueueIssueBindings.statement_pending field); first exact Field.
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
 Store.acc (InterruptPayloadQueueIssueBindings.InterruptPayloadQueueIssueBindings.issue field)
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
End InterruptPayloadQueueIssue.
