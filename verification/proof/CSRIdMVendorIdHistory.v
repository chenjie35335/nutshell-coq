From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel CSRIdBindings CSRIdInitial CSRIdEdge CSRIdObservation
 CSRIdSemantics ActualFlatEdgeView ActualRegisterLane IBFHistory.
Module CSRIdMVendorIdHistory.










Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Definition mvendorid_invariant (_ : firrtl.LoFormalExpr.LoFormalExpr.formal_phase) (states : firrtl.LoCircuit.LoCircuit.circuit_state) : Prop :=
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (41909%num) (firrtl.LoCircuit.LoCircuit.current_values state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (41910%num) (firrtl.LoCircuit.LoCircuit.current_values state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (9695%num) (firrtl.LoCircuit.LoCircuit.current_values state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (41909%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (41910%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (9695%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (8702%num) (firrtl.LoCircuit.LoCircuit.current_values state) = [::true].
Lemma mvendorid_initialize choices sample states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 mvendorid_invariant firrtl.LoFormalExpr.LoFormalExpr.Initial states.
Proof.
 move=> Run.
 have [s41909 [Root41909 [Current41909 Next41909]]] := NutProof.CSRIdInitial.CSRIdInitial.mvendorid_dut_initial_zero choices sample states Run.
 have [s41910 [Root41910 [Current41910 Next41910]]] := NutProof.CSRIdInitial.CSRIdInitial.mvendorid_delay_initial_zero choices sample states Run.
 have [s9695 [Root9695 [Current9695 Next9695]]] := NutProof.CSRIdInitial.CSRIdInitial.mvendorid_reference_initial_zero choices sample states Run.
 rewrite Root41909 in Root41910. have Equal41910 := Some_inj Root41910. subst s41910.
 rewrite Root41909 in Root9695. have Equal9695 := Some_inj Root9695. subst s9695.
 have Predicate := NutProof.CSRIdObservation.CSRIdObservation.mvendorid_evaluation_zero_predicate choices firrtl.LoFormalExpr.LoFormalExpr.Initial [::] sample true states s41909
 Run Root41909 Current41909 Current41910 Current9695.
 exists s41909. repeat split; assumption.
Qed.
Lemma mvendorid_step choices previous_phase index previous sample states :
 mvendorid_invariant previous_phase previous ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
 mvendorid_invariant (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) states.
Proof.
 move=> [old [OldRoot [_ [_ [_ [Old41909 [Old41910 [Old9695 _]]]]]]]] Run.
 have [view _] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) previous sample states Run.
 have Current41909 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (41909%num) 64 (41545%num)
 NutProof.CSRIdBindings.CSRIdBindings.mvendorid_dut_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.mvendorid_dut_decl_suffix old OldRoot
 NutProof.CSRIdBindings.CSRIdBindings.mvendorid_dut_decl_split NutProof.CSRIdBindings.CSRIdBindings.mvendorid_dut_decl_after NutProof.CSRIdBindings.CSRIdBindings.mvendorid_dut_pending_frame.
 rewrite Old41909 in Current41909.
 have Current41910 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (41910%num) 64 (41545%num)
 NutProof.CSRIdBindings.CSRIdBindings.mvendorid_delay_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.mvendorid_delay_decl_suffix old OldRoot
 NutProof.CSRIdBindings.CSRIdBindings.mvendorid_delay_decl_split NutProof.CSRIdBindings.CSRIdBindings.mvendorid_delay_decl_after NutProof.CSRIdBindings.CSRIdBindings.mvendorid_delay_pending_frame.
 rewrite Old41910 in Current41910.
 have Current9695 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (9695%num) 64 (8903%num)
 NutProof.CSRIdBindings.CSRIdBindings.mvendorid_reference_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.mvendorid_reference_decl_suffix old OldRoot
 NutProof.CSRIdBindings.CSRIdBindings.mvendorid_reference_decl_split NutProof.CSRIdBindings.CSRIdBindings.mvendorid_reference_decl_after NutProof.CSRIdBindings.CSRIdBindings.mvendorid_reference_pending_frame.
 rewrite Old9695 in Current9695.
 have [Next41909 [Next41910 [Next9695 Predicate]]] := NutProof.CSRIdEdge.CSRIdEdge.mvendorid_edge_zero view Current41909 Current41910 Current9695.
 exists (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split; first exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 repeat split; assumption.
Qed.
Theorem mvendorid_run_zero choices inputs result :
 generated_lo_run choices inputs = Some result ->
 mvendorid_invariant (firrtl.LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (firrtl.LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run.
 eapply (ibf_successful_run_inductive_invariant choices (0%num) [::lo_module_0] inputs result mvendorid_invariant).
 - exact (mvendorid_initialize choices).
 - exact (mvendorid_step choices).
 - exact Run.
Qed.
End CSRIdMVendorIdHistory.
