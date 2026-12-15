From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel CSRIdBindings CSRIdInitial CSRIdEdge CSRIdObservation
 CSRIdSemantics ActualFlatEdgeView ActualRegisterLane IBFHistory.
Module CSRIdMHartIdHistory.










Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Definition mhartid_invariant (_ : firrtl.LoFormalExpr.LoFormalExpr.formal_phase) (states : firrtl.LoCircuit.LoCircuit.circuit_state) : Prop :=
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (41903%num) (firrtl.LoCircuit.LoCircuit.current_values state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (41904%num) (firrtl.LoCircuit.LoCircuit.current_values state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (9689%num) (firrtl.LoCircuit.LoCircuit.current_values state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (41903%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (41904%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (9689%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (8696%num) (firrtl.LoCircuit.LoCircuit.current_values state) = [::true].
Lemma mhartid_initialize choices sample states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 mhartid_invariant firrtl.LoFormalExpr.LoFormalExpr.Initial states.
Proof.
 move=> Run.
 have [s41903 [Root41903 [Current41903 Next41903]]] := NutProof.CSRIdInitial.CSRIdInitial.mhartid_dut_initial_zero choices sample states Run.
 have [s41904 [Root41904 [Current41904 Next41904]]] := NutProof.CSRIdInitial.CSRIdInitial.mhartid_delay_initial_zero choices sample states Run.
 have [s9689 [Root9689 [Current9689 Next9689]]] := NutProof.CSRIdInitial.CSRIdInitial.mhartid_reference_initial_zero choices sample states Run.
 rewrite Root41903 in Root41904. have Equal41904 := Some_inj Root41904. subst s41904.
 rewrite Root41903 in Root9689. have Equal9689 := Some_inj Root9689. subst s9689.
 have Predicate := NutProof.CSRIdObservation.CSRIdObservation.mhartid_evaluation_zero_predicate choices firrtl.LoFormalExpr.LoFormalExpr.Initial [::] sample true states s41903
 Run Root41903 Current41903 Current41904 Current9689.
 exists s41903. repeat split; assumption.
Qed.
Lemma mhartid_step choices previous_phase index previous sample states :
 mhartid_invariant previous_phase previous ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
 mhartid_invariant (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) states.
Proof.
 move=> [old [OldRoot [_ [_ [_ [Old41903 [Old41904 [Old9689 _]]]]]]]] Run.
 have [view _] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) previous sample states Run.
 have Current41903 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (41903%num) 64 (41545%num)
 NutProof.CSRIdBindings.CSRIdBindings.mhartid_dut_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.mhartid_dut_decl_suffix old OldRoot
 NutProof.CSRIdBindings.CSRIdBindings.mhartid_dut_decl_split NutProof.CSRIdBindings.CSRIdBindings.mhartid_dut_decl_after NutProof.CSRIdBindings.CSRIdBindings.mhartid_dut_pending_frame.
 rewrite Old41903 in Current41903.
 have Current41904 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (41904%num) 64 (41545%num)
 NutProof.CSRIdBindings.CSRIdBindings.mhartid_delay_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.mhartid_delay_decl_suffix old OldRoot
 NutProof.CSRIdBindings.CSRIdBindings.mhartid_delay_decl_split NutProof.CSRIdBindings.CSRIdBindings.mhartid_delay_decl_after NutProof.CSRIdBindings.CSRIdBindings.mhartid_delay_pending_frame.
 rewrite Old41904 in Current41904.
 have Current9689 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (9689%num) 64 (8903%num)
 NutProof.CSRIdBindings.CSRIdBindings.mhartid_reference_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.mhartid_reference_decl_suffix old OldRoot
 NutProof.CSRIdBindings.CSRIdBindings.mhartid_reference_decl_split NutProof.CSRIdBindings.CSRIdBindings.mhartid_reference_decl_after NutProof.CSRIdBindings.CSRIdBindings.mhartid_reference_pending_frame.
 rewrite Old9689 in Current9689.
 have [Next41903 [Next41904 [Next9689 Predicate]]] := NutProof.CSRIdEdge.CSRIdEdge.mhartid_edge_zero view Current41903 Current41904 Current9689.
 exists (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split; first exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 repeat split; assumption.
Qed.
Theorem mhartid_run_zero choices inputs result :
 generated_lo_run choices inputs = Some result ->
 mhartid_invariant (firrtl.LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (firrtl.LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run.
 eapply (ibf_successful_run_inductive_invariant choices (0%num) [::lo_module_0] inputs result mhartid_invariant).
 - exact (mhartid_initialize choices).
 - exact (mhartid_step choices).
 - exact Run.
Qed.
End CSRIdMHartIdHistory.
