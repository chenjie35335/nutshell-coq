From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone LoSelectedPathFacts ReferenceRFHoldPaths ReferenceRFHoldPathView
 ActualFlatEdgeView ReferenceRFRegisterContracts ALUWritebackPipelineContracts.
Theorem reference_x2_hold_port_in_view choices phase previous sample states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 Store.acc (14936%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = from_nat 32 3211443 ->
 Store.acc (9772%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::true] ->
 Store.acc (9910%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 DAC.fit (Fuint 64) (Store.acc (9759%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Instruction Valid. apply (reference_x2_hold_path_value choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 apply selected_path_ready_from_facts.
 - exact (reference_x2_hold_types_in_view choices phase previous sample states view).
 - exact (reference_x2_hold_equations_in_view choices phase previous sample states view).
 - exact (reference_x2_hold_conditions_in_view choices phase previous sample states view Instruction Valid).
Qed.
Theorem reference_x3_hold_port_in_view choices phase previous sample states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 Store.acc (14936%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = from_nat 32 3211443 ->
 Store.acc (9772%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::true] ->
 Store.acc (9908%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 DAC.fit (Fuint 64) (Store.acc (9757%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Instruction Valid. apply (reference_x3_hold_path_value choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 apply selected_path_ready_from_facts.
 - exact (reference_x3_hold_types_in_view choices phase previous sample states view).
 - exact (reference_x3_hold_equations_in_view choices phase previous sample states view).
 - exact (reference_x3_hold_conditions_in_view choices phase previous sample states view Instruction Valid).
Qed.
Theorem reference_add_x2_x3_hold_in_view choices phase previous sample states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 Store.acc (14936%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = from_nat 32 3211443 ->
 Store.acc (9772%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::true] ->
 is_zero (Store.acc (8902%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) = true ->
 Store.acc (9759%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 DAC.fit (Fuint 64) (Store.acc (9759%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) /\
 Store.acc (9757%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 DAC.fit (Fuint 64) (Store.acc (9757%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Instruction Valid Reset.
 have Port2 := reference_x2_hold_port_in_view choices phase previous sample states view Instruction Valid.
 have Port3 := reference_x3_hold_port_in_view choices phase previous sample states view Instruction Valid.
 have Next2 := ReferenceRFRegisterContracts.ReferenceRFRegisterContracts.x2_next_transition view.
 have Next3 := ReferenceRFRegisterContracts.ReferenceRFRegisterContracts.x3_next_transition view.
 rewrite Reset Port2 ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in Next2.
 rewrite Reset Port3 ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in Next3.
 exact (conj Next2 Next3).
Qed.
Print Assumptions reference_add_x2_x3_hold_in_view.
Theorem reference_rf_next_width {choices phase previous sample states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 size (Store.acc (9759%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) = 64 /\
 size (Store.acc (9757%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) = 64.
Proof.
 rewrite (ReferenceRFRegisterContracts.ReferenceRFRegisterContracts.x2_next_transition view)
 (ReferenceRFRegisterContracts.ReferenceRFRegisterContracts.x3_next_transition view).
 split; case: (is_zero _).
 all: first [by rewrite dut_fit_uint_low size_low | by rewrite size_nseq].
Qed.
Theorem reference_add_x2_x3_hold_two_views choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 Store.acc (14936%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) = from_nat 32 3211443 ->
 Store.acc (9772%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) = [::true] ->
 is_zero (Store.acc (8902%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state after))) = true ->
 Store.acc (9759%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) =
 Store.acc (9759%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) /\
 Store.acc (9757%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) =
 Store.acc (9757%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state after)).
Proof.
 move=> Instruction Valid Reset.
 have [Next2 Next3] := reference_add_x2_x3_hold_in_view choices phase middle inputs states after Instruction Valid Reset.
 have [Carry2 Carry3] := ReferenceRFRegisterContracts.ReferenceRFRegisterContracts.reference_rf_current_two_views choices first_phase phase older first_inputs middle inputs states before after.
 have [Width2 Width3] := reference_rf_next_width before.
 have CurrentWidth2 := eq_trans (f_equal size Carry2) Width2.
 have CurrentWidth3 := eq_trans (f_equal size Carry3) Width3.
 have Fit2 := dut_fit_at_width 64 _ CurrentWidth2.
 have Fit3 := dut_fit_at_width 64 _ CurrentWidth3.
 exact (conj (eq_trans Next2 Fit2) (eq_trans Next3 Fit3)).
Qed.
Print Assumptions reference_rf_next_width.
Print Assumptions reference_add_x2_x3_hold_two_views.

(* A third actual view turns the exact next-state hold into an observable
   current-state hold. The preceding view supplies the register-width fact. *)
Theorem reference_add_x2_x3_hold_three_views choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2) :
 Store.acc (14936%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)) = from_nat 32 3211443 ->
 Store.acc (9772%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)) = [::true] ->
 is_zero (Store.acc (8902%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))) = true ->
 Store.acc (9759%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state v2)) =
 Store.acc (9759%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)) /\
 Store.acc (9757%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state v2)) =
 Store.acc (9757%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)).
Proof.
 move=> Instruction Valid Reset.
 have [Hold2 Hold3] := reference_add_x2_x3_hold_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Instruction Valid Reset.
 have [Carry2 Carry3] := ReferenceRFRegisterContracts.ReferenceRFRegisterContracts.reference_rf_current_two_views choices p1 p2 s0 i1 s1 i2 s2 v1 v2.
 exact (conj (eq_trans Carry2 Hold2) (eq_trans Carry3 Hold3)).
Qed.
Print Assumptions reference_add_x2_x3_hold_three_views.
