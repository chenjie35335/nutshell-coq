From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution.
Module LSUResponseStateCone.
Export SharedCircuitAliases.ExportCircuit.
Export SharedCircuitAliases.ExportNodes.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module T := ValueFlowTypedTargets.ValueFlowTypedTargets.
Import ActualFlatEdgeView.
Definition positions : seq nat := [::17929;17934;17931;17935;17936;17930;17932;17933;17937;17938;17939;17943;17944;17941;17942;17945;17946;17947;17948;17949;17950;17951;17952;17953;17954].
Definition nodes : seq C.stmt := [::lo_module_0_stmt_17929;lo_module_0_stmt_17934;lo_module_0_stmt_17931;lo_module_0_stmt_17935;lo_module_0_stmt_17936;lo_module_0_stmt_17930;lo_module_0_stmt_17932;lo_module_0_stmt_17933;lo_module_0_stmt_17937;lo_module_0_stmt_17938;lo_module_0_stmt_17939;lo_module_0_stmt_17943;lo_module_0_stmt_17944;lo_module_0_stmt_17941;lo_module_0_stmt_17942;lo_module_0_stmt_17945;lo_module_0_stmt_17946;lo_module_0_stmt_17947;lo_module_0_stmt_17948;lo_module_0_stmt_17949;lo_module_0_stmt_17950;lo_module_0_stmt_17951;lo_module_0_stmt_17952;lo_module_0_stmt_17953;lo_module_0_stmt_17954].
Definition frontier (finish enable valid reqready ready reqvalid pf partial a b:bool) := [::
 (80154%num,(Fuint 1,[::finish]));(80157%num,(Fuint 1,[::enable]));
 (80161%num,(Fuint 1,[::valid]));(80162%num,(Fuint 1,[::reqready]));
 (80190%num,(Fuint 1,[::ready]));(80196%num,(Fuint 1,[::reqvalid]));
 (80464%num,(Fuint 1,[::pf]));(80519%num,(Fuint 1,[::partial]));
 (80458%num,(Fuint 2,[::a;b]))].
Definition next (finish enable valid reqready ready reqvalid pf partial a b:bool) :=
 if b then (if a then 0 else if ready && valid then (if partial then 3 else 0) else 2)
 else (if a then (if finish then (if pf then 0 else 2) else 1)
 else (if reqready && reqvalid then (if enable then 1 else 2) else 0)).
Definition targets finish enable valid reqready ready reqvalid pf partial a b :=
 [::(80457%num,(Fuint 2,from_nat 2 (next finish enable valid reqready ready reqvalid pf partial a b)))].
Lemma selected : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma certificate finish enable valid reqready ready reqvalid pf partial a b : all
 (fun target=>T.check_typed_value_target target.1 target.2.1 target.2.2
 (V.run_value_flow (frontier finish enable valid reqready ready reqvalid pf partial a b) nodes)) (targets finish enable valid reqready ready reqvalid pf partial a b).
Proof. destruct finish,enable,valid,reqready,ready,reqvalid,pf,partial,a,b; vm_compute; reflexivity. Qed.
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
 (view:edge_view choices phase previous inputs states) finish enable valid reqready ready reqvalid pf partial a b id typ word :
 V.frontier_facts (view_types view) (C.current_values (view_state view)) (frontier finish enable valid reqready ready reqvalid pf partial a b) ->
 List.In (id,(typ,word)) (targets finish enable valid reqready ready reqvalid pf partial a b) ->
 TE.vtyp id (view_types view) = typ /\ Store.acc id (C.current_values (view_state view)) = word.
Proof.
 move=> Front InList.
 have Check := N.all_list_member _ _ _ _ (certificate finish enable valid reqready ready reqvalid pf partial a b) InList.
 exact (T.checked_typed_value_target_sound _ _ _ _ _ choices phase [::]
 (view_types view) (C.current_values (view_state view)) Front (equations view) Check).
Qed.
Print Assumptions control_value.
End LSUResponseStateCone.
