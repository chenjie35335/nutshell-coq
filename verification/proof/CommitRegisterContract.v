From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane CommitRegisterBindings
 WBUControlFields WBUControlBindings RFWriteCone ReferenceValidCommit.



Theorem commit_next_on_valid choices phase previous sample states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 is_zero (Store.acc (7922%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = true ->
 Store.acc (7921%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true] ->
 Store.acc (8388%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::true].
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
Theorem reference_valid_two_views choices first_phase phase older first_inputs middle inputs states
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 is_zero (Store.acc (7922%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)) = true ->
 Store.acc (7921%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before) = [::true] ->
 Store.acc (9772%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) = [::true].
Proof.
 move=> NoReset Valid.
 have Next := commit_next_on_valid choices first_phase older first_inputs middle before NoReset Valid.
 have Carry := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after (8388%num) 1 (7923%num) NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_prefix NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_suffix
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before) NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_split NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_after NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_pending_frame.
 apply (reference_valid_from_commit_register choices phase middle inputs states after).
 by rewrite Carry Next.
Qed.
Print Assumptions commit_next_on_valid.
Print Assumptions reference_valid_two_views.
