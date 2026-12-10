From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import CSRExceptionQueueWriteBindings CSRExceptionQueueWriteRegisterView CSRExceptionQueueSelectionBindings.
Module CSRExceptionQueueWrite.
Import QueuePacketWriteSemantics.QueuePacketWriteSemantics.
Lemma member_list (T : eqType) (x : T) xs : x \in xs -> List.In x xs.
Proof.
 elim: xs=>[|y ys IH]; first by rewrite in_nil.
 rewrite in_cons. move/orP=>[/eqP E|Rest].
 - subst x. left. reflexivity.
 - right. exact (IH Rest).
Qed.
Lemma input_fields : all (fun p=>
 ((input0 p,Fuint (width p)) \in CSRExceptionQueueWriteBindings.CSRExceptionQueueWriteBindings.typed_fields) &&
 ((input1 p,Fuint (width p)) \in CSRExceptionQueueWriteBindings.CSRExceptionQueueWriteBindings.typed_fields))
 CSRExceptionQueueWriteBindings.CSRExceptionQueueWriteBindings.lanes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma register_fields : all (fun p=>
 (reg p,Fuint (width p)) \in CSRExceptionQueueSelectionBindings.CSRExceptionQueueSelectionBindings.typed_fields)
 CSRExceptionQueueWriteBindings.CSRExceptionQueueWriteBindings.lanes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_equations {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) p :
 List.In p CSRExceptionQueueWriteBindings.CSRExceptionQueueWriteBindings.lanes ->
 List.Forall (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_equation choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view)) (nodes p).
Proof.
 intros Member. apply List.Forall_forall. intros st Node.
 cbn [nodes List.In] in Node.
 repeat destruct Node as [Eq|Node]; try contradiction; subst st;
 (apply ActualFlatEdgeView.ActualFlatEdgeView.view_nodes;
 apply (CSRExceptionQueueWriteBindings.CSRExceptionQueueWriteBindings.node_pending p);
 [exact Member|cbn [nodes List.In]; tauto]).
Qed.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) p :
 List.In p CSRExceptionQueueWriteBindings.CSRExceptionQueueWriteBindings.lanes ->
 Store.acc (reg p) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit (Fuint (width p))
 (payload p (ActualRegisterLane.ActualRegisterLane.lane_store view)
 (select (slot p) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 intro Member.
 have [word [Value Next]]:=CSRExceptionQueueWriteRegisterView.CSRExceptionQueueWriteRegisterView.lane_next_driver
 p choices phase previous inputs states view Member.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value (driver p) choices phase [::]
 (LoFormalExpr.LoFormalExpr.ConnectionBody (reg p))
 (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 have Equal:=Some_inj Value. rewrite <-Equal in Next. rewrite Next.
 have Reg:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ register_fields Member.
 have Inputs:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ input_fields Member.
 move/andP:Inputs=>[I0 I1].
 apply (write_value choices phase [::]).
 - apply CSRExceptionQueueSelectionBindings.CSRExceptionQueueSelectionBindings.field_type.
   exact (member_list _ _ _ Reg).
 - apply CSRExceptionQueueWriteBindings.CSRExceptionQueueWriteBindings.field_type.
   exact (member_list _ _ _ I0).
 - apply CSRExceptionQueueWriteBindings.CSRExceptionQueueWriteBindings.field_type.
   exact (member_list _ _ _ I1).
 - exact (node_equations view p Member).
Qed.
Definition input0_field field : VarOrder.T := nth (3367%num) [::(3367%num);(3368%num);(3369%num);(3370%num);(3371%num);(3372%num);(3373%num);(3374%num);(3375%num);(3376%num);(3377%num);(3378%num);(3379%num);(3380%num);(3381%num);(3382%num)] field.
Definition input1_field field : VarOrder.T := nth (2957%num) [::(2957%num);(2959%num);(2961%num);(2963%num);(2965%num);(2967%num);(2969%num);(2971%num);(2973%num);(2975%num);(2977%num);(2979%num);(2981%num);(2983%num);(2985%num);(2987%num)] field.
Definition field_payload field position store which := match which with
 | Keep => Store.acc (CSRExceptionQueueSelectionBindings.CSRExceptionQueueSelectionBindings.source field position) store
 | Zero => from_nat (CSRExceptionQueueSelectionBindings.CSRExceptionQueueSelectionBindings.width field) 0
 | Input0 => Store.acc (input0_field field) store
 | Input1 => Store.acc (input1_field field) store end.
Lemma lane_shape field position : field < 16 -> position < 4 ->
 let p:=CSRExceptionQueueWriteBindings.CSRExceptionQueueWriteBindings.lane_at field position in
 reg p=CSRExceptionQueueSelectionBindings.CSRExceptionQueueSelectionBindings.source field position /\
 width p=CSRExceptionQueueSelectionBindings.CSRExceptionQueueSelectionBindings.width field /\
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
 Store.acc (CSRExceptionQueueSelectionBindings.CSRExceptionQueueSelectionBindings.source field position)
 (ActualRegisterLane.ActualRegisterLane.lane_store after)=
 LoCircuit.LoCircuit.fit (Fuint (CSRExceptionQueueSelectionBindings.CSRExceptionQueueSelectionBindings.width field))
 (field_payload field position (ActualRegisterLane.ActualRegisterLane.lane_store before)
 (select position (ActualFlatEdgeView.ActualFlatEdgeView.view_types before)
 (ActualRegisterLane.ActualRegisterLane.lane_store before))).
Proof.
 intros Position field Field.
 have Member:=CSRExceptionQueueWriteBindings.CSRExceptionQueueWriteBindings.at_member field position Field Position.
 have [R [W [S [I0 I1]]]]:=lane_shape field position Field Position.
 have Carry:=CSRExceptionQueueWriteRegisterView.CSRExceptionQueueWriteRegisterView.lane_current_two_views
 (CSRExceptionQueueWriteBindings.CSRExceptionQueueWriteBindings.lane_at field position)
 choices first_phase phase older first_inputs middle inputs states before after Member.
 have Next:=actual_next before _ Member.
 rewrite -R Carry Next W S.
 unfold payload,field_payload. rewrite R I0 I1 W. reflexivity.
Qed.
Print Assumptions actual_next.
Print Assumptions actual_packet_write.
End CSRExceptionQueueWrite.
