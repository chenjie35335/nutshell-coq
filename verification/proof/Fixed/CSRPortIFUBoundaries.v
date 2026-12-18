From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution.
Module CSRPortIFUBoundaries.
Export SharedCircuitAliases.ExportCircuit.
Export SharedCircuitAliases.ExportNodes.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module T := ValueFlowTypedTargets.ValueFlowTypedTargets.
Import ActualFlatEdgeView.
Definition positions : seq nat := [::9736;9737;9738;9739;9740;9741;9742;9743;9744;9745;9746;9747;9748;9749;9750;9751;9752;9753;9754;9755;9756;9757;9758;9759;9760;9761;9762;9763;9764;9765;9766;9767;9768;9769;9770;9771;9772;9773;9774;9775;9776;9777;9778;9779;9780;9781;9782;9783].
Definition nodes : seq C.stmt := [::lo_module_0_stmt_9736;lo_module_0_stmt_9737;lo_module_0_stmt_9738;lo_module_0_stmt_9739;lo_module_0_stmt_9740;lo_module_0_stmt_9741;lo_module_0_stmt_9742;lo_module_0_stmt_9743;lo_module_0_stmt_9744;lo_module_0_stmt_9745;lo_module_0_stmt_9746;lo_module_0_stmt_9747;lo_module_0_stmt_9748;lo_module_0_stmt_9749;lo_module_0_stmt_9750;lo_module_0_stmt_9751;lo_module_0_stmt_9752;lo_module_0_stmt_9753;lo_module_0_stmt_9754;lo_module_0_stmt_9755;lo_module_0_stmt_9756;lo_module_0_stmt_9757;lo_module_0_stmt_9758;lo_module_0_stmt_9759;lo_module_0_stmt_9760;lo_module_0_stmt_9761;lo_module_0_stmt_9762;lo_module_0_stmt_9763;lo_module_0_stmt_9764;lo_module_0_stmt_9765;lo_module_0_stmt_9766;lo_module_0_stmt_9767;lo_module_0_stmt_9768;lo_module_0_stmt_9769;lo_module_0_stmt_9770;lo_module_0_stmt_9771;lo_module_0_stmt_9772;lo_module_0_stmt_9773;lo_module_0_stmt_9774;lo_module_0_stmt_9775;lo_module_0_stmt_9776;lo_module_0_stmt_9777;lo_module_0_stmt_9778;lo_module_0_stmt_9779;lo_module_0_stmt_9780;lo_module_0_stmt_9781;lo_module_0_stmt_9782;lo_module_0_stmt_9783].
Definition frontier (a b c r u v j t:bool):=[::(86874%num,(Fuint 3,[::a;b;c]));(86792%num,(Fuint 1,[::r]));(81715%num,(Fuint 4,[::u;v;j;t]))].
Definition targets (a b c r u v j t:bool):=[::(86878%num,(Fuint 1,[::~~a && (if b then (if c then r else r || v) else ~~r || u)]));(86875%num,(Fuint 1,[::~~a && (if b then ~~c && ~~r && ~~v else r && ~~u)]));(86868%num,(Fuint 1,[::~~a && b && c && ~~r && ~~j]));(86864%num,(Fuint 1,[::~~a && b && c && ~~r && j]))].
Lemma selected : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma certificate a b c r u v j t : all
 (fun target=>T.check_typed_value_target target.1 target.2.1 target.2.2
 (V.run_value_flow (frontier a b c r u v j t) nodes))
 (targets a b c r u v j t).
Proof. destruct a,b,c,r,u,v,j,t; vm_compute; reflexivity. Qed.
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
 (view:edge_view choices phase previous inputs states) a b c r u v j t id typ word :
 V.frontier_facts (view_types view) (C.current_values (view_state view)) (frontier a b c r u v j t) ->
 List.In (id,(typ,word)) (targets a b c r u v j t) ->
 TE.vtyp id (view_types view) = typ /\ Store.acc id (C.current_values (view_state view)) = word.
Proof.
 move=> Front InList.
 have Check := N.all_list_member _ _ _ _ (certificate a b c r u v j t) InList.
 exact (T.checked_typed_value_target_sound _ _ _ _ _ choices phase [::]
 (view_types view) (C.current_values (view_state view)) Front (equations view) Check).
Qed.
Print Assumptions control_value.
End CSRPortIFUBoundaries.
