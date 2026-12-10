From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic MscratchRegisterBindings MscratchRegisterStep ActualFlatEdgeView ActualRegisterLane RFInitializationBase ParameterizedRFTransitionCone IBFHistory MscratchHistoryFrames.
Module MscratchWidthHistoryOptimized.
Strategy -100 [nut_pending nut_initial_known].
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (41899%num)) nut_pending.
Proof. exact NutProof.MscratchHistoryFrames.MscratchHistoryFrames.dut_pending_frame. Qed.
Definition invariant (_ : LoFormalExpr.LoFormalExpr.formal_phase) (states : LoCircuit.LoCircuit.circuit_state) : Prop :=
 exists state, LoCircuit.LoCircuit.state_at [::] states = Some state /\
 size (Store.acc (41899%num) (LoCircuit.LoCircuit.current_values state)) = 64 /\
 size (Store.acc (41899%num) (LoCircuit.LoCircuit.next_registers state)) = 64.
Lemma initialize choices inputs states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 invariant LoFormalExpr.LoFormalExpr.Initial states.
Proof.
 move=> Run.
 have [state [Root [Current Next]]] := RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (41899%num) 64 (41545%num)
 NutProof.MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_prefix NutProof.MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_suffix Logic.eq_refl
 NutProof.MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_split NutProof.MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_after pending_frame Run.
 exists state. split; first exact Root.
 split.
 - exact (Logic.eq_trans (f_equal (@size bool) Current) (@size_nseq bool 64 false)).
 - exact (Logic.eq_trans (f_equal (@size bool) Next) (@size_nseq bool 64 false)).
Qed.
Lemma step choices previous_phase index previous inputs states :
 invariant previous_phase previous ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle index) 1 [::lo_module_0] (0%num) [::] previous inputs false = Some states ->
 invariant (LoFormalExpr.LoFormalExpr.Cycle index) states.
Proof.
 move=> [old [OldRoot [_ OldWidth]]] Run.
 have [view _] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices (LoFormalExpr.LoFormalExpr.Cycle index) previous inputs states Run.
 have Current := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (41899%num) 64 (41545%num)
 NutProof.MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_prefix NutProof.MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_suffix old OldRoot
 NutProof.MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_split NutProof.MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_after pending_frame.
 exists (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split; first exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 split; first by rewrite -/(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) Current.
 by rewrite NutProof.MscratchRegisterStep.MscratchRegisterStep.mscratch_dut_next NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Theorem run_width choices inputs result :
 generated_lo_run choices inputs = Some result ->
 invariant (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run.
 eapply (ibf_successful_run_inductive_invariant choices (0%num) [::lo_module_0] inputs result invariant).
 - exact (initialize choices).
 - exact (step choices).
 - exact Run.
Qed.
Theorem capture_from_previous_run choices inputs result phase sample states :
 generated_lo_run choices inputs = Some result ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] (LoCircuit.LoCircuit.final_state result) sample false = Some states ->
 exists state, LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (41900%num) (LoCircuit.LoCircuit.next_registers state) = Store.acc (41899%num) (LoCircuit.LoCircuit.current_values state).
Proof.
 move=> Run Edge.
 have [old [Root [_ Width]]] := run_width choices inputs result Run.
 have [view _] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices phase (LoCircuit.LoCircuit.final_state result) sample states Edge.
 have Current := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (41899%num) 64 (41545%num)
 NutProof.MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_prefix NutProof.MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_suffix old Root
 NutProof.MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_split NutProof.MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_after pending_frame.
 exists (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split; first exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 apply NutProof.MscratchRegisterStep.MscratchRegisterStep.delay_capture. by rewrite Current.
Qed.
Print Assumptions run_width.
Print Assumptions capture_from_previous_run.
End MscratchWidthHistoryOptimized.
