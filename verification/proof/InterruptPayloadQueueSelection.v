(* Metadata bundle: fields0..11 are real intrVec11..0; fields12..15 retain exceptionVec3..0 as unused spare lanes. Transport uses the original SAME queue origin/EXFunctionHistory, never a new alignment map. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import InterruptPayloadQueueSelectionBindings QueueSlot0ValidIf ALUWritebackPipelineContracts DUTQueuePacketIndex.
Module InterruptPayloadQueueSelection.
Import InterruptPayloadQueueSelectionBindings.InterruptPayloadQueueSelectionBindings.
Lemma source_types {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) field slot :
 List.In field fields -> slot < 4 ->
 TE.vtyp (source field slot) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint (width field).
Proof.
 intros Field Slot. apply field_type.
 cbn [fields iota List.In] in Field.
 repeat destruct Field as [Eq|Field]; try contradiction; subst field;
 destruct slot as [|[|[|[|slot]]]]; try (cbn in Slot; discriminate);
 vm_compute; tauto.
Qed.
Lemma selected_field {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) field slot :
 List.In field fields -> slot < 4 ->
 Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 slot ->
 TE.vtyp (output field) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint (width field) /\
 Store.acc (output field) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit (Fuint (width field))
 (Store.acc (source field slot) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Field Slot Tail.
 have IndexType:=field_type view (312%num) (Fuint 2) (List.in_eq _ _).
 have T0:=source_types view field 0 Field (erefl true).
 have T1:=source_types view field 1 Field (erefl true).
 have T2:=source_types view field 2 Field (erefl true).
 have T3:=source_types view field 3 Field (erefl true).
 have Equations : List.Forall (fun st => match st with Snode sink body =>
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (ActualRegisterLane.ActualRegisterLane.lane_store view) sink body | _ => False end) (statements field).
 { apply List.Forall_forall. intros st Member.
   cbn [statements List.In] in Member.
   repeat destruct Member as [Eq|Member]; try contradiction; subst st;
   (apply ActualFlatEdgeView.ActualFlatEdgeView.view_nodes;
   apply (node_pending field); [exact Field|cbn [statements List.In]; tauto]). }
 inversion Equations as [|? ? E0 Rest0]. subst.
 inversion Rest0 as [|? ? E1 Rest1]. subst.
 inversion Rest1 as [|? ? E2 Rest2]. subst.
 inversion Rest2 as [|? ? E3 Rest3]. subst.
 cbn in E0,E1,E2,E3.
 have N0:=proj1 E0.
 cbn [LoFirrtl.type_of_fexpr] in N0. rewrite T0 in N0.
 have [N1 V1]:=QueuePacketMux.QueuePacketMux.mux_value choices phase [::] _ _ _ _ 1 slot _ _ _
 (erefl true) Slot IndexType Tail T1 N0 E1.
 have [N2 V2]:=QueuePacketMux.QueuePacketMux.mux_value choices phase [::] _ _ _ _ 2 slot _ _ _
 (erefl true) Slot IndexType Tail T2 N1 E2.
 have [N3 V3]:=QueuePacketMux.QueuePacketMux.mux_value choices phase [::] _ _ _ _ 3 slot _ _ _
 (erefl true) Slot IndexType Tail T3 N2 E3.
 split; first exact N3.
 destruct slot as [|[|[|[|slot]]]]; try (cbn in Slot; discriminate).
 - have [_ V0]:=QueueSlot0ValidIf.QueueSlot0ValidIf.index_zero_validif_value choices phase [::] _ _
     (node0 field) (312%num) (source field 0) (width field) IndexType Tail T0 E0.
   cbn -[LoCircuit.LoCircuit.fit] in V1,V2,V3. rewrite V3 V2 V1 V0 !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent. reflexivity.
 - cbn -[LoCircuit.LoCircuit.fit] in V1,V2,V3. rewrite V3 V2 V1 !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent. reflexivity.
 - cbn -[LoCircuit.LoCircuit.fit] in V2,V3. rewrite V3 V2 !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent. reflexivity.
 - exact V3.
Qed.
Print Assumptions selected_field.
Theorem actual_packet_selection choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 exists slot, slot < 4 /\
 Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 slot /\
 forall field, List.In field fields ->
 Store.acc (output field) (ActualRegisterLane.ActualRegisterLane.lane_store after)=
 LoCircuit.LoCircuit.fit (Fuint (width field))
 (Store.acc (source field slot) (ActualRegisterLane.ActualRegisterLane.lane_store after)).
Proof.
 have [Bound Encoding]:=DUTQueuePacketIndex.DUTQueuePacketIndex.actual_tail_index
 choices first_phase phase older first_inputs middle inputs states before after.
 eexists. split; first exact Bound. split; first exact Encoding.
 intros field Field. exact (proj2 (selected_field after field _ Field Bound Encoding)).
Qed.
Print Assumptions actual_packet_selection.
End InterruptPayloadQueueSelection.
