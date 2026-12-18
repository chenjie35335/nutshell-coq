From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution.
Module CSRPortIFUCacheStateCone.
Export SharedCircuitAliases.ExportCircuit.
Export SharedCircuitAliases.ExportNodes.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module T := ValueFlowTypedTargets.ValueFlowTypedTargets.
Import ActualFlatEdgeView.
Definition positions : seq nat := [::96891;96896;96897;96898;96900;96901;96903;96904;96906;96907;96910;96911;96915;96916;96917;96918;96919;96920;96922].
Definition nodes : seq C.stmt := [::lo_module_0_stmt_96891;lo_module_0_stmt_96896;lo_module_0_stmt_96897;lo_module_0_stmt_96898;lo_module_0_stmt_96900;lo_module_0_stmt_96901;lo_module_0_stmt_96903;lo_module_0_stmt_96904;lo_module_0_stmt_96906;lo_module_0_stmt_96907;lo_module_0_stmt_96910;lo_module_0_stmt_96911;lo_module_0_stmt_96915;lo_module_0_stmt_96916;lo_module_0_stmt_96917;lo_module_0_stmt_96918;lo_module_0_stmt_96919;lo_module_0_stmt_96920;lo_module_0_stmt_96922].
Definition frontier (accepted mmio memreq memresp mmioreq mmiodone released a b c:bool) := [::
 (5591%num,(Fuint 3,[::a;b;c]));(5669%num,(Fuint 1,[::accepted]));
 (5670%num,(Fuint 1,[::mmio]));(5667%num,(Fuint 1,[::memreq]));
 (5666%num,(Fuint 1,[::memresp]));(5665%num,(Fuint 1,[::mmioreq]));
 (5663%num,(Fuint 1,[::mmiodone]));(5660%num,(Fuint 1,[::released]))].
Definition next (accepted mmio memreq memresp mmioreq mmiodone released a b c:bool) :=
 if c then (if b then (if a then 7 else 6) else (if a then (if released then 0 else 5) else (if mmiodone then 5 else 4)))
 else (if b then (if a then (if mmioreq then 4 else 3) else (if memresp then 5 else 2))
 else (if a then (if memreq then 2 else 1) else (if accepted then (if mmio then 3 else 1) else 0))).
Definition targets accepted mmio memreq memresp mmioreq mmiodone released a b c := [::(5590%num,(Fuint 3,from_nat 3 (next accepted mmio memreq memresp mmioreq mmiodone released a b c)))].
Lemma selected : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma certificate accepted mmio memreq memresp mmioreq mmiodone released a b c : all
 (fun target=>T.check_typed_value_target target.1 target.2.1 target.2.2
 (V.run_value_flow (frontier accepted mmio memreq memresp mmioreq mmiodone released a b c) nodes)) (targets accepted mmio memreq memresp mmioreq mmiodone released a b c).
Proof.
 destruct a,b,c.
 - vm_compute; reflexivity.
 - destruct mmioreq; vm_compute; reflexivity.
 - destruct released; vm_compute; reflexivity.
 - destruct memreq; vm_compute; reflexivity.
 - vm_compute; reflexivity.
 - destruct memresp; vm_compute; reflexivity.
 - destruct mmiodone; vm_compute; reflexivity.
 - destruct accepted,mmio; vm_compute; reflexivity.
Qed.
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
 (view:edge_view choices phase previous inputs states) accepted mmio memreq memresp mmioreq mmiodone released a b c id typ word :
 V.frontier_facts (view_types view) (C.current_values (view_state view)) (frontier accepted mmio memreq memresp mmioreq mmiodone released a b c) ->
 List.In (id,(typ,word)) (targets accepted mmio memreq memresp mmioreq mmiodone released a b c) ->
 TE.vtyp id (view_types view) = typ /\ Store.acc id (C.current_values (view_state view)) = word.
Proof.
 move=> Front InList.
 have Check := N.all_list_member _ _ _ _ (certificate accepted mmio memreq memresp mmioreq mmiodone released a b c) InList.
 exact (T.checked_typed_value_target_sound _ _ _ _ _ choices phase [::]
 (view_types view) (C.current_values (view_state view)) Front (equations view) Check).
Qed.
Print Assumptions control_value.
End CSRPortIFUCacheStateCone.
