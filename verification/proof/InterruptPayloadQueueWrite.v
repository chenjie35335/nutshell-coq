(* Metadata bundle: fields0..11 are real intrVec11..0; fields12..15 retain exceptionVec3..0 as unused spare lanes. Transport uses the original SAME queue origin/EXFunctionHistory, never a new alignment map. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import InterruptPayloadQueueWriteBindings InterruptPayloadQueueWriteRegisterView InterruptPayloadQueueSelectionBindings.
Module InterruptPayloadQueueWrite.
Import QueuePacketWriteSemantics.QueuePacketWriteSemantics.
Lemma member_list (T : eqType) (x : T) xs : x \in xs -> List.In x xs.
Proof.
 elim: xs=>[|y ys IH]; first by rewrite in_nil.
 rewrite in_cons. move/orP=>[/eqP E|Rest].
 - subst x. left. reflexivity.
 - right. exact (IH Rest).
Qed.
Lemma input_fields : all (fun p=>
 ((input0 p,Fuint (width p)) \in InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.typed_fields) &&
 ((input1 p,Fuint (width p)) \in InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.typed_fields))
 InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma register_fields : all (fun p=>
 (reg p,Fuint (width p)) \in InterruptPayloadQueueSelectionBindings.InterruptPayloadQueueSelectionBindings.typed_fields)
 InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_equations {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) p :
 List.In p InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes ->
 List.Forall (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_equation choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view)) (nodes p).
Proof.
 intros Member. apply List.Forall_forall. intros st Node.
 cbn [nodes List.In] in Node.
 repeat destruct Node as [Eq|Node]; try contradiction; subst st;
 (apply ActualFlatEdgeView.ActualFlatEdgeView.view_nodes;
 apply (InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.node_pending p);
 [exact Member|cbn [nodes List.In]; tauto]).
Qed.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) p :
 List.In p InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lanes ->
 Store.acc (reg p) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit (Fuint (width p))
 (payload p (ActualRegisterLane.ActualRegisterLane.lane_store view)
 (select (slot p) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 intro Member.
 have [word [Value Next]]:=InterruptPayloadQueueWriteRegisterView.InterruptPayloadQueueWriteRegisterView.lane_next_driver
 p choices phase previous inputs states view Member.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value (driver p) choices phase [::]
 (LoFormalExpr.LoFormalExpr.ConnectionBody (reg p))
 (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 have Equal:=Some_inj Value. rewrite <-Equal in Next. rewrite Next.
 have Reg:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ register_fields Member.
 have Inputs:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ input_fields Member.
 move/andP:Inputs=>[I0 I1].
 apply (write_value choices phase [::]).
 - apply InterruptPayloadQueueSelectionBindings.InterruptPayloadQueueSelectionBindings.field_type.
   exact (member_list _ _ _ Reg).
 - apply InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.field_type.
   exact (member_list _ _ _ I0).
 - apply InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.field_type.
   exact (member_list _ _ _ I1).
 - exact (node_equations view p Member).
Qed.
Definition input0_field field : VarOrder.T := nth (3355%num) [::(3355%num);(3356%num);(3357%num);(3358%num);(3359%num);(3360%num);(3361%num);(3362%num);(3363%num);(3364%num);(3365%num);(3366%num);(3379%num);(3380%num);(3381%num);(3382%num)] field.
Definition input1_field field : VarOrder.T := nth (2933%num) [::(2933%num);(2935%num);(2937%num);(2939%num);(2941%num);(2943%num);(2945%num);(2947%num);(2949%num);(2951%num);(2953%num);(2955%num);(2981%num);(2983%num);(2985%num);(2987%num)] field.
Definition field_payload field position store which := match which with
 | Keep => Store.acc (InterruptPayloadQueueSelectionBindings.InterruptPayloadQueueSelectionBindings.source field position) store
 | Zero => from_nat (InterruptPayloadQueueSelectionBindings.InterruptPayloadQueueSelectionBindings.width field) 0
 | Input0 => Store.acc (input0_field field) store
 | Input1 => Store.acc (input1_field field) store end.
Lemma lane_shape field position : field < 16 -> position < 4 ->
 let p:=InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lane_at field position in
 reg p=InterruptPayloadQueueSelectionBindings.InterruptPayloadQueueSelectionBindings.source field position /\
 width p=InterruptPayloadQueueSelectionBindings.InterruptPayloadQueueSelectionBindings.width field /\
 slot p=position /\ input0 p=input0_field field /\ input1 p=input1_field field.
Proof.
 destruct field as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|field]]]]]]]]]]]]]]]]; destruct position as [|[|[|[|position]]]];
 try (cbn; discriminate); intros _ _; vm_compute; repeat split; reflexivity.
Qed.
Theorem actual_packet_write choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) position :
 position < 4 ->
 forall field, field < 16 ->
 Store.acc (InterruptPayloadQueueSelectionBindings.InterruptPayloadQueueSelectionBindings.source field position)
 (ActualRegisterLane.ActualRegisterLane.lane_store after)=
 LoCircuit.LoCircuit.fit (Fuint (InterruptPayloadQueueSelectionBindings.InterruptPayloadQueueSelectionBindings.width field))
 (field_payload field position (ActualRegisterLane.ActualRegisterLane.lane_store before)
 (select position (ActualFlatEdgeView.ActualFlatEdgeView.view_types before)
 (ActualRegisterLane.ActualRegisterLane.lane_store before))).
Proof.
 intros Position field Field.
 have Member:=InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.at_member field position Field Position.
 have [R [W [S [I0 I1]]]]:=lane_shape field position Field Position.
 have Carry:=InterruptPayloadQueueWriteRegisterView.InterruptPayloadQueueWriteRegisterView.lane_current_two_views
 (InterruptPayloadQueueWriteBindings.InterruptPayloadQueueWriteBindings.lane_at field position)
 choices first_phase phase older first_inputs middle inputs states before after Member.
 have Next:=actual_next before _ Member.
 rewrite -R Carry Next W S.
 unfold payload,field_payload. rewrite R I0 I1 W. reflexivity.
Qed.
Print Assumptions actual_next.
Print Assumptions actual_packet_write.
End InterruptPayloadQueueWrite.
