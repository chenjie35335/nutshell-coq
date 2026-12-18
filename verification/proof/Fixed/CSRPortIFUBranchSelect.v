From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution.
Module CSRPortIFUBranchSelect.
Export SharedCircuitAliases.ExportCircuit.
Export SharedCircuitAliases.ExportNodes.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module T := ValueFlowTypedTargets.ValueFlowTypedTargets.
Import ActualFlatEdgeView.
Definition positions : seq nat := [::17536;17537;17540;17542;17543;17568;17569;17576;17577].
Definition nodes : seq C.stmt := [::lo_module_0_stmt_17536;lo_module_0_stmt_17537;lo_module_0_stmt_17540;lo_module_0_stmt_17542;lo_module_0_stmt_17543;lo_module_0_stmt_17568;lo_module_0_stmt_17569;lo_module_0_stmt_17576;lo_module_0_stmt_17577].
Definition frontier (t a b c d e f:bool):=[::(80788%num,(Fuint 1,[::t]));(80819%num,(Fuint 1,[::a]));(80999%num,(Fuint 1,[::b]));(81003%num,(Fuint 1,[::c]));(81001%num,(Fuint 1,[::d]));(76119%num,(Fuint 1,[::e]));(80852%num,(Fuint 1,[::f]))].
Definition targets (t a b c d e f:bool):=[::(80781%num,(Fuint 1,[::e && f && (if ~~t && a then b else ~~c || d)]));(80973%num,(Fuint 1,[::~~t && a]))].
Lemma selected : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma certificate t a b c d e f : all
 (fun target=>T.check_typed_value_target target.1 target.2.1 target.2.2
 (V.run_value_flow (frontier t a b c d e f) nodes))
 (targets t a b c d e f).
Proof. destruct t,a,b,c,d,e,f; vm_compute; reflexivity. Qed.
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
 (view:edge_view choices phase previous inputs states) t a b c d e f id typ word :
 V.frontier_facts (view_types view) (C.current_values (view_state view)) (frontier t a b c d e f) ->
 List.In (id,(typ,word)) (targets t a b c d e f) ->
 TE.vtyp id (view_types view) = typ /\ Store.acc id (C.current_values (view_state view)) = word.
Proof.
 move=> Front InList.
 have Check := N.all_list_member _ _ _ _ (certificate t a b c d e f) InList.
 exact (T.checked_typed_value_target_sound _ _ _ _ _ choices phase [::]
 (view_types view) (C.current_values (view_state view)) Front (equations view) Check).
Qed.
Print Assumptions control_value.
End CSRPortIFUBranchSelect.
