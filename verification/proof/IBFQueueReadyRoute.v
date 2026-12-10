From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion ActualRegisterLane ActualFlatEdgeView.
From NutProof Require Import ReferenceAddPathTypeMembers.
From NutProof Require ReferenceRFActiveEffectBindings.
Module IBFQueueReadyRoute.
Definition typed_fields : seq (VarOrder.T * fgtyp) := [::(46317%num,Fuint 1);(46318%num,Fuint 1)].
Lemma initial_types : all X0TypeEnvironment.X0TypeEnvironment.wire_initial_check typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) typed_fields ->
 TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
 have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member.
 cbn [X0TypeEnvironment.X0TypeEnvironment.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
Print Assumptions field_type.

Definition connections : seq (nat*(VarOrder.T*VarOrder.T)) := [::(9978,(46317%num,51302%num));(15766,(46318%num,46317%num))].
Lemma connection_rows : List.Forall(fun row=>( reference_type_position_statement (Nat.div row.1 128,Nat.modulo row.1 128))=@Sfcnct VarOrder.T row.2.1(@Eref VarOrder.T row.2.2))connections.
Proof. repeat constructor. Qed.
Lemma connection_positions : all(fun row=>ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position (Nat.div row.1 128,Nat.modulo row.1 128))connections=true.
Proof. vm_compute. reflexivity. Qed.
Lemma connection_filters : all(fun row=>~~(row.2.1 \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts))connections=true.
Proof. vm_compute. reflexivity. Qed.
Lemma connection_pending position sink source : List.In(position,(sink,source))connections ->
 List.In(@Sfcnct VarOrder.T sink(@Eref VarOrder.T source))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. intro Member.
 have Row:= (proj1 (List.Forall_forall _ _) connection_rows) _ Member.
 have Valid:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ connection_positions Member.
 have Filter:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ connection_filters Member.
 have Actual:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member (Nat.div position 128,Nat.modulo position 128)Valid.
 rewrite Row in Actual. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. exact(conj Actual Filter).
Qed.
Print Assumptions connection_pending.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids TE.vtyp.
Theorem actual_route {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 46318%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit(Fuint 1)(LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 51302%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 rewrite(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46318%num 46317%num 1 ltac:(apply(connection_pending 15766 46318%num 46317%num);cbn[connections List.In];tauto)ltac:(apply field_type;cbn[typed_fields List.In];tauto)).
 rewrite(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46317%num 51302%num 1 ltac:(apply(connection_pending 9978 46317%num 51302%num);cbn[connections List.In];tauto)ltac:(apply field_type;cbn[typed_fields List.In];tauto)). reflexivity.
Qed.
Print Assumptions actual_route.
End IBFQueueReadyRoute.
