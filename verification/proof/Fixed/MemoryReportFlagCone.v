From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution.
Module MemoryReportFlagCone.
Export SharedCircuitAliases.ExportCircuit.
Export SharedCircuitAliases.ExportNodes.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module T := ValueFlowTypedTargets.ValueFlowTypedTargets.
Import ActualFlatEdgeView.
Definition positions : seq nat := [::101600;101601;101619;101620;101632;101637;101642;101647;101652].
Definition nodes : seq C.stmt := [::lo_module_0_stmt_101600;lo_module_0_stmt_101601;lo_module_0_stmt_101619;lo_module_0_stmt_101620;lo_module_0_stmt_101632;lo_module_0_stmt_101637;lo_module_0_stmt_101642;lo_module_0_stmt_101647;lo_module_0_stmt_101652].
Definition pending_read (r rr wr:bool) := if rr then true else if wr then false else r.
Definition pending_write (w rr wr:bool) := if rr then false else if wr then true else w.
Definition next_read (r w rr wr response:bool) :=
 if response && r then false else pending_read r rr wr.
Definition next_write (r w rr wr response:bool) :=
 if response then if r then pending_write w rr wr
 else if w then false else pending_write w rr wr else pending_write w rr wr.
Definition frontier (r w rr wr response:bool) := [::
 (13%num,(Fuint 1,[::r]));(11%num,(Fuint 1,[::w]));
 (1835%num,(Fuint 1,[::rr]));(1852%num,(Fuint 1,[::wr]));(1808%num,(Fuint 1,[::response]))].
Definition targets r w rr wr response := [::
 (12%num,(Fuint 1,[::next_read r w rr wr response]));
 (10%num,(Fuint 1,[::next_write r w rr wr response]))].
Lemma selected : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma certificate r w rr wr response : all
 (fun target=>T.check_typed_value_target target.1 target.2.1 target.2.2
 (V.run_value_flow (frontier r w rr wr response) nodes)) (targets r w rr wr response).
Proof. destruct r,w,rr,wr,response; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending.
Lemma member st : List.In st nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite -selected. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i InList. exact (N.all_list_member _ _ _ _ bounds InList).
Qed.
Theorem equations {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) :
 List.Forall (V.actual_node_equation choices phase [::] (view_types view)
 (C.current_values (view_state view))) nodes.
Proof.
 apply List.Forall_forall. move=> st InList.
 have Tag := N.all_list_member _ _ _ _ tags InList.
 have Present := member st InList. destruct st; try discriminate Tag.
 apply view_nodes. apply snode_is_pending. exact Present.
Qed.
Theorem control_value {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) r w rr wr response id typ word :
 V.frontier_facts (view_types view) (C.current_values (view_state view)) (frontier r w rr wr response) ->
 List.In (id,(typ,word)) (targets r w rr wr response) ->
 TE.vtyp id (view_types view) = typ /\ Store.acc id (C.current_values (view_state view)) = word.
Proof.
 move=> Front InList.
 have Check := N.all_list_member _ _ _ _ (certificate r w rr wr response) InList.
 exact (T.checked_typed_value_target_sound _ _ _ _ _ choices phase [::]
 (view_types view) (C.current_values (view_state view)) Front (equations view) Check).
Qed.
Print Assumptions control_value.
End MemoryReportFlagCone.
