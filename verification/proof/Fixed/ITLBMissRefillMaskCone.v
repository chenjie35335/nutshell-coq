From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution TLBAccessedBits.
Module ITLBMissRefillMaskCone.
Import ActualFlatEdgeView.
Definition positions : seq nat := [::95733;95734;95735].
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_95733;lo_module_0_stmt_95734;lo_module_0_stmt_95735].
Definition frontier := [::(5762%num,(Fuint 4,zeros 4))].
Definition targets := [::(6846%num,(Fuint 8,TLBAccessedBits.TLBAccessedBits.accessed_mask))].
Lemma selected : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma certificate : all
 (fun target=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target target.1 target.2.1 target.2.2
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier) nodes))
 (targets).
Proof. vm_compute; reflexivity. Qed.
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
Theorem control_value {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) id typ word :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (view_types view) (LoCircuit.LoCircuit.current_values (view_state view)) (frontier) ->
 List.In (id,(typ,word)) (targets) ->
 TE.vtyp id (view_types view) = typ /\ Store.acc id (LoCircuit.LoCircuit.current_values (view_state view)) = word.
Proof.
 move=> Front InList.
 have Check := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate) InList.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::]
 (view_types view) (LoCircuit.LoCircuit.current_values (view_state view)) Front (equations view) Check).
Qed.
Print Assumptions control_value.
End ITLBMissRefillMaskCone.
