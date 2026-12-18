From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution.
Module LSUResponseCone.
Export SharedCircuitAliases.ExportCircuit.
Export SharedCircuitAliases.ExportNodes.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module T := ValueFlowTypedTargets.ValueFlowTypedTargets.
Import ActualFlatEdgeView.
Definition positions : seq nat := [::18033;18034;18035;18036;18037;18038;18039;18040;18041;18042].
Definition nodes : seq C.stmt := [::lo_module_0_stmt_18033;lo_module_0_stmt_18034;lo_module_0_stmt_18035;lo_module_0_stmt_18036;lo_module_0_stmt_18037;lo_module_0_stmt_18038;lo_module_0_stmt_18039;lo_module_0_stmt_18040;lo_module_0_stmt_18041;lo_module_0_stmt_18042].
Definition frontier (pf lma sma partial ready valid a b:bool) := [::
 (80464%num,(Fuint 1,[::pf]));(80187%num,(Fuint 1,[::lma]));
 (80186%num,(Fuint 1,[::sma]));(80519%num,(Fuint 1,[::partial]));
 (80190%num,(Fuint 1,[::ready]));(80161%num,(Fuint 1,[::valid]));
 (80458%num,(Fuint 2,[::a;b]))].
Definition result (pf lma sma partial ready valid a b:bool) :=
 ((pf && (a || b)) || lma || sma) ||
 (if partial then a && b else (ready && valid) && (negb a && b)).
Definition targets pf lma sma partial ready valid a b :=
 [::(80472%num,(Fuint 1,[::result pf lma sma partial ready valid a b]))].
Lemma selected : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma certificate pf lma sma partial ready valid a b : all
 (fun target=>T.check_typed_value_target target.1 target.2.1 target.2.2
 (V.run_value_flow (frontier pf lma sma partial ready valid a b) nodes))
 (targets pf lma sma partial ready valid a b).
Proof. destruct pf,lma,sma,partial,ready,valid,a,b; vm_compute; reflexivity. Qed.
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
 (view:edge_view choices phase previous inputs states) pf lma sma partial ready valid a b id typ word :
 V.frontier_facts (view_types view) (C.current_values (view_state view)) (frontier pf lma sma partial ready valid a b) ->
 List.In (id,(typ,word)) (targets pf lma sma partial ready valid a b) ->
 TE.vtyp id (view_types view) = typ /\ Store.acc id (C.current_values (view_state view)) = word.
Proof.
 move=> Front InList.
 have Check := N.all_list_member _ _ _ _ (certificate pf lma sma partial ready valid a b) InList.
 exact (T.checked_typed_value_target_sound _ _ _ _ _ choices phase [::]
 (view_types view) (C.current_values (view_state view)) Front (equations view) Check).
Qed.
Print Assumptions control_value.
End LSUResponseCone.
