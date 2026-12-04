From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations LoFormalVerification LoVerification.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 CSRDuplicateBindings CSRDuplicateSemantics.
Module CSRDuplicateView.
Module A := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module B := CSRDuplicateBindings.CSRDuplicateBindings.
Module S := CSRDuplicateSemantics.CSRDuplicateSemantics.
Local Opaque lo_module_0_stmts.
(* Actual node equations; no CSR equality is assumed. *)
Theorem pair_21_35 {choices phase previous inputs states}
 (view : A.edge_view choices phase previous inputs states) :
 Store.acc (8658%num) (L.lane_store view) = Store.acc (8686%num) (L.lane_store view) /\
 Store.acc (8659%num) (L.lane_store view) = Store.acc (8687%num) (L.lane_store view).
Proof.
 have M55610 : List.In lo_module_0_stmt_55610 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply B.pending. cbn [B.statements List.In]; tauto. }
 have M55611 : List.In lo_module_0_stmt_55611 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply B.pending. cbn [B.statements List.In]; tauto. }
 have M55612 : List.In lo_module_0_stmt_55612 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply B.pending. cbn [B.statements List.In]; tauto. }
 have M55554 : List.In lo_module_0_stmt_55554 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply B.pending. cbn [B.statements List.In]; tauto. }
 have M55555 : List.In lo_module_0_stmt_55555 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply B.pending. cbn [B.statements List.In]; tauto. }
 have M55556 : List.In lo_module_0_stmt_55556 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply B.pending. cbn [B.statements List.In]; tauto. }
 have [_ Predicate] := S.identical_node_bodies choices phase [::] (A.view_types view)
 (L.lane_store view) (8658%num) (8686%num) _
 (A.view_nodes view _ _ M55610) (A.view_nodes view _ _ M55554) Logic.eq_refl.
 have [ResetTypes ResetValues] := S.identical_node_bodies choices phase [::] (A.view_types view)
 (L.lane_store view) _ _ _
 (A.view_nodes view _ _ M55611) (A.view_nodes view _ _ M55555) Logic.eq_refl.
 split; first exact Predicate.
 exact (S.equal_zero_comparisons choices phase [::] (A.view_types view) (L.lane_store view)
 _ _ _ _ (A.view_nodes view _ _ M55612) (A.view_nodes view _ _ M55556) ResetTypes ResetValues).
Qed.
Print Assumptions pair_21_35.
(* Actual node equations; no CSR equality is assumed. *)
Theorem pair_22_34 {choices phase previous inputs states}
 (view : A.edge_view choices phase previous inputs states) :
 Store.acc (8660%num) (L.lane_store view) = Store.acc (8684%num) (L.lane_store view) /\
 Store.acc (8661%num) (L.lane_store view) = Store.acc (8685%num) (L.lane_store view).
Proof.
 have M55606 : List.In lo_module_0_stmt_55606 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply B.pending. cbn [B.statements List.In]; tauto. }
 have M55607 : List.In lo_module_0_stmt_55607 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply B.pending. cbn [B.statements List.In]; tauto. }
 have M55608 : List.In lo_module_0_stmt_55608 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply B.pending. cbn [B.statements List.In]; tauto. }
 have M55558 : List.In lo_module_0_stmt_55558 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply B.pending. cbn [B.statements List.In]; tauto. }
 have M55559 : List.In lo_module_0_stmt_55559 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply B.pending. cbn [B.statements List.In]; tauto. }
 have M55560 : List.In lo_module_0_stmt_55560 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply B.pending. cbn [B.statements List.In]; tauto. }
 have [_ Predicate] := S.identical_node_bodies choices phase [::] (A.view_types view)
 (L.lane_store view) (8660%num) (8684%num) _
 (A.view_nodes view _ _ M55606) (A.view_nodes view _ _ M55558) Logic.eq_refl.
 have [ResetTypes ResetValues] := S.identical_node_bodies choices phase [::] (A.view_types view)
 (L.lane_store view) _ _ _
 (A.view_nodes view _ _ M55607) (A.view_nodes view _ _ M55559) Logic.eq_refl.
 split; first exact Predicate.
 exact (S.equal_zero_comparisons choices phase [::] (A.view_types view) (L.lane_store view)
 _ _ _ _ (A.view_nodes view _ _ M55608) (A.view_nodes view _ _ M55560) ResetTypes ResetValues).
Qed.
Print Assumptions pair_22_34.
(* Actual node equations; no CSR equality is assumed. *)
Theorem pair_23_39 {choices phase previous inputs states}
 (view : A.edge_view choices phase previous inputs states) :
 Store.acc (8662%num) (L.lane_store view) = Store.acc (8694%num) (L.lane_store view) /\
 Store.acc (8663%num) (L.lane_store view) = Store.acc (8695%num) (L.lane_store view).
Proof.
 have M55602 : List.In lo_module_0_stmt_55602 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply B.pending. cbn [B.statements List.In]; tauto. }
 have M55603 : List.In lo_module_0_stmt_55603 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply B.pending. cbn [B.statements List.In]; tauto. }
 have M55604 : List.In lo_module_0_stmt_55604 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply B.pending. cbn [B.statements List.In]; tauto. }
 have M55538 : List.In lo_module_0_stmt_55538 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply B.pending. cbn [B.statements List.In]; tauto. }
 have M55539 : List.In lo_module_0_stmt_55539 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply B.pending. cbn [B.statements List.In]; tauto. }
 have M55540 : List.In lo_module_0_stmt_55540 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply B.pending. cbn [B.statements List.In]; tauto. }
 have [_ Predicate] := S.identical_node_bodies choices phase [::] (A.view_types view)
 (L.lane_store view) (8662%num) (8694%num) _
 (A.view_nodes view _ _ M55602) (A.view_nodes view _ _ M55538) Logic.eq_refl.
 have [ResetTypes ResetValues] := S.identical_node_bodies choices phase [::] (A.view_types view)
 (L.lane_store view) _ _ _
 (A.view_nodes view _ _ M55603) (A.view_nodes view _ _ M55539) Logic.eq_refl.
 split; first exact Predicate.
 exact (S.equal_zero_comparisons choices phase [::] (A.view_types view) (L.lane_store view)
 _ _ _ _ (A.view_nodes view _ _ M55604) (A.view_nodes view _ _ M55540) ResetTypes ResetValues).
Qed.
Print Assumptions pair_23_39.
End CSRDuplicateView.
