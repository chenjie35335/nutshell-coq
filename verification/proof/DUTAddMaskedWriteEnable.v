From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone DUTAdd64Membership ActualFlatEdgeView DUTAddControlView DUTAddControlTypes DUTAddWenFlow.
Definition wen_bit_connections : seq OX_C.stmt :=
 [::lo_module_0_stmt_56531;lo_module_0_stmt_56474;lo_module_0_stmt_18087;lo_module_0_stmt_18086;lo_module_0_stmt_21402;lo_module_0_stmt_18085].
Definition wen_bit_connection_positions : seq nat := [::56531;56474;18087;18086;21402;18085].
Lemma wen_bit_connection_slice :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) wen_bit_connection_positions = wen_bit_connections.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_bit_connection_bounds : all (fun i => i < size lo_module_0_stmts) wen_bit_connection_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma wen_bit_connection_filter : all x0_pending_filter wen_bit_connections = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids.
Lemma wen_bit_connection_member st : List.In st wen_bit_connections -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- wen_bit_connection_slice. apply selected_nth_member. intros i Member.
 exact (OX_N.all_list_member _ _ _ _ wen_bit_connection_bounds Member).
Qed.
Lemma wen_bit_connection_pending st : List.In st wen_bit_connections -> List.In st (OX_C.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold OX_C.pending. apply List.filter_In. split; first exact (wen_bit_connection_member _ Member).
 exact (OX_N.all_list_member _ _ _ _ wen_bit_connection_filter Member).
Qed.
Print Assumptions wen_bit_connection_pending.

Module BW := ActualFlatEdgeView.ActualFlatEdgeView.
Lemma wen_connection_single_bit choices phase previous inputs states
 (view:BW.edge_view choices phase previous inputs states) sink source :
 List.In (@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) wen_bit_connections ->
 List.In (sink,Fuint 1) dut_add_control_type_frontier ->
 exists bit, Store.acc sink (BW.C.current_values (BW.view_state view)) = [::bit].
Proof.
 move=> Member TypeMember.
 have Typ := dut_control_view_type choices phase previous inputs states view sink (Fuint 1) TypeMember.
 have [word [Value Sink]] := BW.view_connections view sink (@Eref VarOrder.T source) (wen_bit_connection_pending _ Member).
 have Width : size (Store.acc sink (BW.C.current_values (BW.view_state view))) = 1.
 { rewrite Sink Typ dut_fit_uint_low. exact (size_low _ _). }
 destruct (Store.acc sink (BW.C.current_values (BW.view_state view))) as [|b [|c rest]] eqn:E; cbn in Width; try discriminate.
 exists b. reflexivity.
Qed.
Theorem dut_add_masked_wen_from_control choices phase previous inputs states
 (view:BW.edge_view choices phase previous inputs states) :
 Store.acc (7963%num) (BW.C.current_values (BW.view_state view)) = [::true] ->
 Store.acc (7967%num) (BW.C.current_values (BW.view_state view)) = from_nat 3 0 ->
 Store.acc (41698%num) (BW.C.current_values (BW.view_state view)) = [::true].
Proof.
 move=> Wen FU.
 have [flush V7951] : exists bit, Store.acc (7951%num) (BW.C.current_values (BW.view_state view)) = [::bit].
 { apply (wen_connection_single_bit choices phase previous inputs states view (7951%num) (7950%num)).
   - cbn [wen_bit_connections List.In]; tauto.
   - cbn [dut_add_control_type_frontier List.In]; tauto. }
 have [valid V8009] : exists bit, Store.acc (8009%num) (BW.C.current_values (BW.view_state view)) = [::bit].
 { apply (wen_connection_single_bit choices phase previous inputs states view (8009%num) (7680%num)).
   - cbn [wen_bit_connections List.In]; tauto.
   - cbn [dut_add_control_type_frontier List.In]; tauto. }
 have [storemis V41523] : exists bit, Store.acc (41523%num) (BW.C.current_values (BW.view_state view)) = [::bit].
 { apply (wen_connection_single_bit choices phase previous inputs states view (41523%num) (44971%num)).
   - cbn [wen_bit_connections List.In]; tauto.
   - cbn [dut_add_control_type_frontier List.In]; tauto. }
 have [loadmis V41526] : exists bit, Store.acc (41526%num) (BW.C.current_values (BW.view_state view)) = [::bit].
 { apply (wen_connection_single_bit choices phase previous inputs states view (41526%num) (44972%num)).
   - cbn [wen_bit_connections List.In]; tauto.
   - cbn [dut_add_control_type_frontier List.In]; tauto. }
 have [csrfix V41787] : exists bit, Store.acc (41787%num) (BW.C.current_values (BW.view_state view)) = [::bit].
 { apply (wen_connection_single_bit choices phase previous inputs states view (41787%num) (42038%num)).
   - cbn [wen_bit_connections List.In]; tauto.
   - cbn [dut_add_control_type_frontier List.In]; tauto. }
 have [pagefault V41798] : exists bit, Store.acc (41798%num) (BW.C.current_values (BW.view_state view)) = [::bit].
 { apply (wen_connection_single_bit choices phase previous inputs states view (41798%num) (44973%num)).
   - cbn [wen_bit_connections List.In]; tauto.
   - cbn [dut_add_control_type_frontier List.In]; tauto. }
 have Values : forall identifier typ word, List.In (identifier,(typ,word)) (dut_add_wen_frontier flush valid storemis loadmis csrfix pagefault) -> Store.acc identifier (BW.C.current_values (BW.view_state view)) = word.
 { move=> identifier typ word Member.
 cbn [dut_add_wen_frontier List.In] in Member.
 repeat destruct Member as [Equal|Member]; try contradiction; inversion Equal; subst; assumption. }
 exact (proj2 (dut_add_masked_wen_in_view choices phase previous inputs states view flush valid storemis loadmis csrfix pagefault Values)).
Qed.
Print Assumptions dut_add_masked_wen_from_control.
