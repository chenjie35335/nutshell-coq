From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane CommitRegisterBindings
 WBUControlFields WBUControlBindings RFWriteCone ReferenceValidCommit.
Module CB := CommitRegisterBindings.CommitRegisterBindings.
Module CV := ActualFlatEdgeView.ActualFlatEdgeView.
Module CL := ActualRegisterLane.ActualRegisterLane.
Theorem commit_next_on_valid choices phase previous sample states
 (view:CV.edge_view choices phase previous sample states) :
 is_zero (Store.acc (7922%num) (CL.lane_store view)) = true ->
 Store.acc (7921%num) (CL.lane_store view) = [::true] ->
 Store.acc (8388%num) (CV.C.next_registers (CV.view_state view)) = [::true].
Proof.
 move=> NoReset Valid.
 have [word [Value Next]] := CL.lane_driver_value view (8388%num) 1 (7923%num)
 CB.commit_decl_prefix CB.commit_decl_suffix CB.commit_drive_prefix CB.commit_drive_suffix CB.commit_driver_body
 CB.commit_decl_split CB.commit_drive_split CB.commit_reg_member CB.commit_decl_before CB.commit_decl_after CB.commit_drive_after.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value CB.commit_driver_body choices phase [::]
 (LoFormalExpr.LoFormalExpr.ConnectionBody (8388%num)) (CL.lane_store view) (CV.view_types view) Logic.eq_refl) in Value.
 have Word := Some_inj Value. rewrite -Word in Next.
 unfold CB.commit_driver_body in Next.
 rewrite RFWriteCone.RFWriteCone.value_mux !RFWriteCone.RFWriteCone.value_ref NoReset Valid in Next.
 have ValidType : TE.vtyp (7921%num) (CV.view_types view) = Fuint 1.
 { apply (WBUControlFields.WBUControlFields.control_type view).
   unfold WBUControlBindings.WBUControlBindings.control_frontier; repeat (first [left; reflexivity|right]). }
 cbn [LoFirrtl.type_of_fexpr] in Next. rewrite ValidType in Next.
 exact Next.
Qed.
Theorem reference_valid_two_views choices first_phase phase older first_inputs middle inputs states
 (before:CV.edge_view choices first_phase older first_inputs middle)
 (after:CV.edge_view choices phase middle inputs states) :
 is_zero (Store.acc (7922%num) (CL.lane_store before)) = true ->
 Store.acc (7921%num) (CL.lane_store before) = [::true] ->
 Store.acc (9772%num) (CL.lane_store after) = [::true].
Proof.
 move=> NoReset Valid.
 have Next := commit_next_on_valid choices first_phase older first_inputs middle before NoReset Valid.
 have Carry := CL.lane_current_carry after (8388%num) 1 (7923%num) CB.commit_decl_prefix CB.commit_decl_suffix
 (CV.view_state before) (CV.view_root before) CB.commit_decl_split CB.commit_decl_after CB.commit_pending_frame.
 apply (reference_valid_from_commit_register choices phase middle inputs states after).
 by rewrite Carry Next.
Qed.
Print Assumptions commit_next_on_valid.
Print Assumptions reference_valid_two_views.
