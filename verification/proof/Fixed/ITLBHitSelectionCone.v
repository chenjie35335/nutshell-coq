From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution TLBAccessedBits.
Module ITLBHitSelectionCone.
Import ActualFlatEdgeView.
Definition positions : seq nat := [::95412;95413;95414;95415;95416;95417;95418;95419;95439;95440;95441;95442;95443].
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_95412;lo_module_0_stmt_95413;lo_module_0_stmt_95414;lo_module_0_stmt_95415;lo_module_0_stmt_95416;lo_module_0_stmt_95417;lo_module_0_stmt_95418;lo_module_0_stmt_95419;lo_module_0_stmt_95439;lo_module_0_stmt_95440;lo_module_0_stmt_95441;lo_module_0_stmt_95442;lo_module_0_stmt_95443].
Definition frontier (b0 b1 b2 b3 v0 v1 v2 v3:bool) := [::(7088%num,(Fuint 1,[::b0]));(7089%num,(Fuint 1,[::b1]));(7084%num,(Fuint 1,[::b2]));(7085%num,(Fuint 1,[::b3]));(6638%num,(Fuint 1,[::true]));(7063%num,(Fuint 4,[::v0;v1;v2;v3]))].
Definition targets (b0 b1 b2 b3 v0 v1 v2 v3:bool) := [::(7079%num,(Fuint 1,[::b0 || b1 || b2 || b3]));(7062%num,(Fuint 1,[::b0]));(7061%num,(Fuint 1,[::b1]));(7060%num,(Fuint 1,[::b2]));(7059%num,(Fuint 1,[::b3]))].
Lemma selected : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma certificate b0 b1 b2 b3 v0 v1 v2 v3 : all
 (fun target=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target target.1 target.2.1 target.2.2
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier b0 b1 b2 b3 v0 v1 v2 v3) nodes))
 (targets b0 b1 b2 b3 v0 v1 v2 v3).
Proof. destruct b0,b1,b2,b3,v0,v1,v2,v3; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.pending.
Lemma member st : List.In st nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite -selected. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i InList. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds InList).
Qed.
Theorem equations {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) :
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::] (view_types view)
 (LoCircuit.LoCircuit.current_values (view_state view))) nodes.
Proof.
 apply List.Forall_forall. move=> st InList.
 have Tag := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags InList.
 have Present := member st InList. destruct st; try discriminate Tag.
 apply view_nodes. apply snode_is_pending. exact Present.
Qed.
Theorem control_value (b0 b1 b2 b3 v0 v1 v2 v3:bool) {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) id typ word :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (view_types view) (LoCircuit.LoCircuit.current_values (view_state view)) (frontier b0 b1 b2 b3 v0 v1 v2 v3) ->
 List.In (id,(typ,word)) (targets b0 b1 b2 b3 v0 v1 v2 v3) ->
 TE.vtyp id (view_types view) = typ /\ Store.acc id (LoCircuit.LoCircuit.current_values (view_state view)) = word.
Proof.
 move=> Front InList.
 have Check := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate b0 b1 b2 b3 v0 v1 v2 v3) InList.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::]
 (view_types view) (LoCircuit.LoCircuit.current_values (view_state view)) Front (equations view) Check).
Qed.
Print Assumptions control_value.
End ITLBHitSelectionCone.
