From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 CommitInstructionContract CommitRegisterContract ReferenceInstructionCommitGeneral
 ReferenceValidCommit ReferenceValidTypes LoInputKeys OriginalX0Assertion
 DUTAdd64Membership CommitRegisterBindings WBUControlFields WBUControlBindings RFWriteCone.


Local Opaque lo_module_0_stmts OX_C.pending OX_C.reg_ids OX_C.type_env TE.vtyp.

(* This is the physical commit payload transport.  It holds even for an
   invalid payload; architectural execution requires the validity premise
   in the second theorem below.  The fits retain all connection semantics. *)
Theorem reference_instruction_two_views_general choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc (9773%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) =
 NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.fit (Fuint 32) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.fit (Fuint 32)
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.fit (Fuint 32) (extract 31 0
     (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.fit (Fuint 64) (Store.acc (7920%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)))))).
Proof.
 have Input := reference_instruction_from_commit_register_general
   choices p1 s0 i1 s1 after.
 have Carry := commit_instruction_two_views
   choices p0 p1 older i0 s0 i1 s1 before after.
 change (Store.acc (9773%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) =
   NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.fit (Fuint 32) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.fit (Fuint 32)
     (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.fit (Fuint 32) (extract 31 0
       (Store.acc (8387%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)))))) in Input.
 by rewrite Carry in Input.
Qed.
Print Assumptions reference_instruction_two_views_general.

Theorem valid_commit_observation_general choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 is_zero (Store.acc (7922%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)) = true ->
 Store.acc (7921%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before) = [::true] ->
 Store.acc (9773%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) =
 NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.fit (Fuint 32) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.fit (Fuint 32)
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.fit (Fuint 32) (extract 31 0
     (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.fit (Fuint 64) (Store.acc (7920%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)))))) /\
 Store.acc (9772%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) = [::true].
Proof.
 move=> NoReset Valid. split.
 - exact (reference_instruction_two_views_general
     choices p0 p1 older i0 s0 i1 s1 before after).
 - exact (reference_valid_two_views
     choices p0 p1 older i0 s0 i1 s1 before after NoReset Valid).
Qed.
Print Assumptions valid_commit_observation_general.

Theorem reference_valid_from_commit_register_boolean choices phase previous sample states (bit:bool)
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 Store.acc (8388%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::bit] ->
 Store.acc (9772%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::bit].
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
 change (Store.acc (8603%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::bit]) in V8603.
 have T8900 : TE.vtyp (8900%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
 { apply Types. unfold reference_valid_runtime_wires; repeat (first [left; reflexivity|right]). }
 have P8900 : List.In lo_module_0_stmt_55678 (OX_C.pending lo_module_0_stmts).
 { apply reference_valid_connection_pending. unfold reference_valid_connections; repeat (first [left; reflexivity|right]). }
 have [word8900 [E8900 V8900]] := @NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections choices phase previous sample states view (8900%num) (@Eref VarOrder.T (8603%num)) P8900.
 change (Some (Store.acc (8603%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) = Some word8900) in E8900.
 have Equal8900 := Some_inj E8900. subst word8900.
 rewrite T8900 V8603 in V8900.
 change (Store.acc (8900%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::bit]) in V8900.
 have T9772 : TE.vtyp (9772%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
 { apply Types. unfold reference_valid_runtime_wires; repeat (first [left; reflexivity|right]). }
 have P9772 : List.In lo_module_0_stmt_54602 (OX_C.pending lo_module_0_stmts).
 { apply reference_valid_connection_pending. unfold reference_valid_connections; repeat (first [left; reflexivity|right]). }
 have [word9772 [E9772 V9772]] := @NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections choices phase previous sample states view (9772%num) (@Eref VarOrder.T (8900%num)) P9772.
 change (Some (Store.acc (8900%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) = Some word9772) in E9772.
 have Equal9772 := Some_inj E9772. subst word9772.
 rewrite T9772 V8900 in V9772.
 change (Store.acc (9772%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::bit]) in V9772.
 exact V9772.
Qed.
Print Assumptions reference_valid_from_commit_register_boolean.


Theorem commit_next_on_boolean choices phase previous sample states (bit:bool)
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 is_zero (Store.acc (7922%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = true ->
 Store.acc (7921%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::bit] ->
 Store.acc (8388%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::bit].
Proof.
 move=> NoReset Valid.
 have [word [Value Next]] := NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view (8388%num) 1 (7923%num)
 NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_prefix NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_suffix NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_drive_prefix NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_drive_suffix NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_driver_body
 NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_split NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_drive_split NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_reg_member NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_before NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_after NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_drive_after.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_driver_body choices phase [::]
 (LoFormalExpr.LoFormalExpr.ConnectionBody (8388%num)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 have Word := Some_inj Value. rewrite -Word in Next.
 unfold NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_driver_body in Next.
 rewrite RFWriteCone.RFWriteCone.value_mux !RFWriteCone.RFWriteCone.value_ref NoReset Valid in Next.
 have ValidType : TE.vtyp (7921%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
 { apply (WBUControlFields.WBUControlFields.control_type view).
   unfold WBUControlBindings.WBUControlBindings.control_frontier; repeat (first [left; reflexivity|right]). }
 cbn [LoFirrtl.type_of_fexpr] in Next. rewrite ValidType in Next.
 exact Next.
Qed.
Print Assumptions commit_next_on_boolean.

Theorem commit_next_on_reset choices phase previous sample states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 is_zero (Store.acc (7922%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = false ->
 Store.acc (8388%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::false].
Proof.
 move=> Reset.
 have [word [Value Next]] := NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view (8388%num) 1 (7923%num)
 NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_prefix NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_suffix NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_drive_prefix NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_drive_suffix NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_driver_body
 NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_split NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_drive_split NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_reg_member NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_before NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_after NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_drive_after.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_driver_body choices phase [::]
 (LoFormalExpr.LoFormalExpr.ConnectionBody (8388%num)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Value.
 have Word := Some_inj Value. rewrite -Word in Next.
 unfold NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_driver_body in Next.
 rewrite RFWriteCone.RFWriteCone.value_mux !RFWriteCone.RFWriteCone.value_ref Reset in Next.
 have ValidType : TE.vtyp (7921%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
 { apply (WBUControlFields.WBUControlFields.control_type view).
   unfold WBUControlBindings.WBUControlBindings.control_frontier; repeat (first [left; reflexivity|right]). }
 cbn [LoFirrtl.type_of_fexpr] in Next. rewrite ValidType in Next.
 exact Next.
Qed.
Print Assumptions commit_next_on_reset.

Theorem reference_valid_two_views_boolean choices p0 p1 older i0 s0 i1 s1 (bit:bool)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 is_zero (Store.acc (7922%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)) = true ->
 Store.acc (7921%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before) = [::bit] ->
 Store.acc (9772%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) = [::bit].
Proof.
 move=> NoReset Valid.
 have Next := commit_next_on_boolean choices p0 older i0 s0 bit before NoReset Valid.
 have Carry := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after (8388%num) 1 (7923%num)
   NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_prefix NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_suffix
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)
   NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_split NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_after NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_pending_frame.
 apply (reference_valid_from_commit_register_boolean choices p1 s0 i1 s1 bit after).
 by rewrite Carry Next.
Qed.
Print Assumptions reference_valid_two_views_boolean.

Theorem reference_valid_two_views_reset choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 is_zero (Store.acc (7922%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)) = false ->
 Store.acc (9772%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) = [::false].
Proof.
 move=> Reset.
 have Next := commit_next_on_reset choices p0 older i0 s0 before Reset.
 have Carry := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after (8388%num) 1 (7923%num)
   NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_prefix NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_suffix
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)
   NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_split NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_after NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_pending_frame.
 apply (reference_valid_from_commit_register_boolean choices p1 s0 i1 s1 false after).
 by rewrite Carry Next.
Qed.
Print Assumptions reference_valid_two_views_reset.
