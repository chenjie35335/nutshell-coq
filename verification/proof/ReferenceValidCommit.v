From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone DUTAdd64Membership ActualFlatEdgeView ReferenceValidTypes LoInputKeys.
Definition reference_valid_connections : seq OX_C.stmt :=
 [::lo_module_0_stmt_54602;lo_module_0_stmt_55678;lo_module_0_stmt_55875].
Definition reference_valid_connection_positions : seq nat := [::54602;55678;55875].
Lemma reference_valid_connection_slice :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) reference_valid_connection_positions = reference_valid_connections.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_valid_connection_bounds : all (fun i => i < size lo_module_0_stmts) reference_valid_connection_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_valid_connection_filter : all x0_pending_filter reference_valid_connections = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids.
Lemma reference_valid_connection_member st : List.In st reference_valid_connections -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- reference_valid_connection_slice. apply selected_nth_member. intros i Member.
 exact (OX_N.all_list_member _ _ _ _ reference_valid_connection_bounds Member).
Qed.
Lemma reference_valid_connection_pending st : List.In st reference_valid_connections -> List.In st (OX_C.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold OX_C.pending. apply List.filter_In. split; first exact (reference_valid_connection_member _ Member).
 exact (OX_N.all_list_member _ _ _ _ reference_valid_connection_filter Member).
Qed.
Print Assumptions reference_valid_connection_pending.


Theorem reference_valid_from_commit_register choices phase previous sample states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 Store.acc (8388%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::true] ->
 Store.acc (9772%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::true].
Proof.
 move=> Commit.
 have Types identifier : List.In (identifier,Fuint 1) reference_valid_runtime_wires ->
 TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
 { move=> Member.
   have Initial := OX_N.all_list_member _ _ _ _ reference_valid_runtime_initial_types Member.
   have Outside := OX_N.all_list_member _ _ _ _ reference_valid_runtime_outside_pending Member.
   cbn [OX_T.wire_initial_check] in Initial. move/eqP: Initial => Initial.
   have Frame : TE.find identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = TE.find identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.type_env lo_module_0_ports lo_module_0_stmts).
   { eapply OX_X.x0_settle_type_frame; [exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_settle view)|exact Outside]. }
   have Converted := type_find_congruence identifier _ _ Frame.
   by rewrite Converted Initial. }
 have T8603 : TE.vtyp (8603%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
 { apply Types. unfold reference_valid_runtime_wires; repeat (first [left; reflexivity|right]). }
 have P8603 : List.In lo_module_0_stmt_55875 (OX_C.pending lo_module_0_stmts).
 { apply reference_valid_connection_pending. unfold reference_valid_connections; repeat (first [left; reflexivity|right]). }
 have [word8603 [E8603 V8603]] := @NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections choices phase previous sample states view (8603%num) (@Eref VarOrder.T (8388%num)) P8603.
 change (Some (Store.acc (8388%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) = Some word8603) in E8603.
 have Equal8603 := Some_inj E8603. subst word8603.
 rewrite T8603 Commit in V8603.
 change (Store.acc (8603%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::true]) in V8603.
 have T8900 : TE.vtyp (8900%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
 { apply Types. unfold reference_valid_runtime_wires; repeat (first [left; reflexivity|right]). }
 have P8900 : List.In lo_module_0_stmt_55678 (OX_C.pending lo_module_0_stmts).
 { apply reference_valid_connection_pending. unfold reference_valid_connections; repeat (first [left; reflexivity|right]). }
 have [word8900 [E8900 V8900]] := @NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections choices phase previous sample states view (8900%num) (@Eref VarOrder.T (8603%num)) P8900.
 change (Some (Store.acc (8603%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) = Some word8900) in E8900.
 have Equal8900 := Some_inj E8900. subst word8900.
 rewrite T8900 V8603 in V8900.
 change (Store.acc (8900%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::true]) in V8900.
 have T9772 : TE.vtyp (9772%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
 { apply Types. unfold reference_valid_runtime_wires; repeat (first [left; reflexivity|right]). }
 have P9772 : List.In lo_module_0_stmt_54602 (OX_C.pending lo_module_0_stmts).
 { apply reference_valid_connection_pending. unfold reference_valid_connections; repeat (first [left; reflexivity|right]). }
 have [word9772 [E9772 V9772]] := @NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections choices phase previous sample states view (9772%num) (@Eref VarOrder.T (8900%num)) P9772.
 change (Some (Store.acc (8900%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) = Some word9772) in E9772.
 have Equal9772 := Some_inj E9772. subst word9772.
 rewrite T9772 V8900 in V9772.
 change (Store.acc (9772%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::true]) in V9772.
 exact V9772.
Qed.
Print Assumptions reference_valid_from_commit_register.
