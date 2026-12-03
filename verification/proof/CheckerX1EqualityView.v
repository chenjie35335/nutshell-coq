From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone DUTAdd64Membership ActualFlatEdgeView CheckerX1Types CheckerX1Equality LoInputKeys ReferenceAddPathTypes ReferenceAddPathFrontier.
Definition checker_equality_connections : seq OX_C.stmt :=
 [::lo_module_0_stmt_55390;lo_module_0_stmt_55879;lo_module_0_stmt_54455].
Definition checker_equality_connection_positions : seq nat := [::55390;55879;54455].
Lemma checker_equality_connection_slice :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) checker_equality_connection_positions = checker_equality_connections.
Proof. vm_compute. reflexivity. Qed.
Lemma checker_equality_connection_bounds : all (fun i => i < size lo_module_0_stmts) checker_equality_connection_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma checker_equality_connection_filter : all x0_pending_filter checker_equality_connections = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids.
Lemma checker_equality_connection_member st : List.In st checker_equality_connections -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- checker_equality_connection_slice. apply selected_nth_member. intros i Member.
 exact (OX_N.all_list_member _ _ _ _ checker_equality_connection_bounds Member).
Qed.
Lemma checker_equality_connection_pending st : List.In st checker_equality_connections -> List.In st (OX_C.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold OX_C.pending. apply List.filter_In. split; first exact (checker_equality_connection_member _ Member).
 exact (OX_N.all_list_member _ _ _ _ checker_equality_connection_filter Member).
Qed.
Print Assumptions checker_equality_connection_pending.

Module CE := ActualFlatEdgeView.ActualFlatEdgeView.
Theorem checker_x1_equal_in_view choices phase previous sample states
 (view:CE.edge_view choices phase previous sample states) :
 let store := CE.C.current_values (CE.view_state view) in
 to_Zpos (Store.acc (8598%num) store) = to_Zpos (Store.acc (9113%num) store) ->
 Store.acc (8768%num) store = [::true].
Proof.
 cbn zeta. move=> Numeric.
 have LeftType : TE.vtyp (8598%num) (CE.view_types view) = Fuint 64.
 { have Member : List.In (8598%num,Fuint 64) checker_x1_runtime_wires.
   { unfold checker_x1_runtime_wires; by right; right; right; left. }
   have Initial := OX_N.all_list_member _ _ _ _ checker_x1_runtime_initial_types Member.
   have Outside := OX_N.all_list_member _ _ _ _ checker_x1_runtime_outside_pending Member.
   cbn [OX_T.wire_initial_check] in Initial. move/eqP: Initial => Initial.
   have Frame : TE.find (8598%num) (CE.view_types view) = TE.find (8598%num) (CE.C.type_env lo_module_0_ports lo_module_0_stmts).
   { eapply OX_X.x0_settle_type_frame; [exact (CE.view_settle view)|exact Outside]. }
   have Converted := type_find_congruence (8598%num) _ _ Frame.
   by rewrite Converted Initial. }
 have RightType : TE.vtyp (9113%num) (CE.view_types view) = Fuint 64.
 { have Facts := reference_add_frontier_types_in_view choices phase previous sample states view.
   apply (proj1 (List.Forall_forall _ _) Facts (9113%num,Fuint 64)). by left. }
 have Node : dut_add64_node_equation choices phase [::] (CE.view_types view)
 (CE.C.current_values (CE.view_state view)) lo_module_0_stmt_55390.
 { apply (CE.view_nodes view). apply (checker_equality_connection_pending lo_module_0_stmt_55390). by left. }
 have LeftConnection := @CE.view_connections choices phase previous sample states view (8598%num) (@Eref VarOrder.T (8597%num)).
 have LeftMember : List.In lo_module_0_stmt_55879 checker_equality_connections by right; left.
 specialize (LeftConnection (checker_equality_connection_pending _ LeftMember)).
 have RightConnection := @CE.view_connections choices phase previous sample states view (9113%num) (@Eref VarOrder.T (9912%num)).
 have RightMember : List.In lo_module_0_stmt_54455 checker_equality_connections by right; right; left.
 specialize (RightConnection (checker_equality_connection_pending _ RightMember)).
 apply (checker_x1_numeric_equality choices phase [::] (CE.view_types view) _ Node LeftType RightType); last exact Numeric.
 - destruct LeftConnection as [word [Value Sink]]. rewrite Sink LeftType dut_fit_uint_low. exact (size_low _ _).
 - destruct RightConnection as [word [Value Sink]]. rewrite Sink RightType dut_fit_uint_low. exact (size_low _ _).
Qed.
Print Assumptions checker_x1_equal_in_view.
