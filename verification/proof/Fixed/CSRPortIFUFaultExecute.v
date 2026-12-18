From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution.
Module CSRPortIFUFaultExecute.
Export SharedCircuitAliases.ExportCircuit.
Export SharedCircuitAliases.ExportNodes.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module T := ValueFlowTypedTargets.ValueFlowTypedTargets.
Import ActualFlatEdgeView.
Definition positions : seq nat := [::23074;23075;23076;23077;23078].
Definition nodes : seq C.stmt := [::lo_module_0_stmt_23074;lo_module_0_stmt_23075;lo_module_0_stmt_23076;lo_module_0_stmt_23077;lo_module_0_stmt_23078].
Definition frontier (a b c v l y:bool):=[::(8367%num,(Fuint 3,[::a;b;c]));(8409%num,(Fuint 1,[::v]));(76438%num,(Fuint 1,[::y]));(76439%num,(Fuint 1,[::l]))].
Definition targets (a b c v l y:bool):=[::(76400%num,(Fuint 1,[::v && (if c then true else if b then (if a then true else y) else if a then l else true)]))].
Lemma selected : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma certificate a b c v l y : all
 (fun target=>T.check_typed_value_target target.1 target.2.1 target.2.2
 (V.run_value_flow (frontier a b c v l y) nodes))
 (targets a b c v l y).
Proof. destruct a,b,c,v,l,y; vm_compute; reflexivity. Qed.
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
 (view:edge_view choices phase previous inputs states) a b c v l y id typ word :
 V.frontier_facts (view_types view) (C.current_values (view_state view)) (frontier a b c v l y) ->
 List.In (id,(typ,word)) (targets a b c v l y) ->
 TE.vtyp id (view_types view) = typ /\ Store.acc id (C.current_values (view_state view)) = word.
Proof.
 move=> Front InList.
 have Check := N.all_list_member _ _ _ _ (certificate a b c v l y) InList.
 exact (T.checked_typed_value_target_sound _ _ _ _ _ choices phase [::]
 (view_types view) (C.current_values (view_state view)) Front (equations view) Check).
Qed.
Print Assumptions control_value.
End CSRPortIFUFaultExecute.
