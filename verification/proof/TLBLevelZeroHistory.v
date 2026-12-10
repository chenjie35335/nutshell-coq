From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel TLBLevelZeroBindings TLBLevelZeroEdge TLBLevelZeroObservation
 RFInitializationBase ActualFlatEdgeView ActualRegisterLane IBFHistory.
Module TLBLevelZeroHistory.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Definition invariant (_ : LoFormalExpr.LoFormalExpr.formal_phase) states :=
 exists state, LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (8858%num) (LoCircuit.LoCircuit.next_registers state) = nseq 7 false /\
 Store.acc (8809%num) (LoCircuit.LoCircuit.current_values state) = [::true].
Lemma initialize choices sample states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 invariant LoFormalExpr.LoFormalExpr.Initial states.
Proof.
 intro Run.
 have [state [Root [Current Next]]] := RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] sample states
 lo_module_0_ports lo_module_0_stmts (8858%num) 7 (8605%num)
 TLBLevelZeroBindings.TLBLevelZeroBindings.level0_decl_prefix TLBLevelZeroBindings.TLBLevelZeroBindings.level0_decl_suffix Logic.eq_refl
 TLBLevelZeroBindings.TLBLevelZeroBindings.level0_decl_split TLBLevelZeroBindings.TLBLevelZeroBindings.level0_decl_after TLBLevelZeroBindings.TLBLevelZeroBindings.level0_pending_frame Run.
 exists state. split; [exact Root|]. split; [exact Next|].
 exact (TLBLevelZeroObservation.TLBLevelZeroObservation.evaluation_zero_predicate choices LoFormalExpr.LoFormalExpr.Initial [::] sample true states state Run Root Current).
Qed.
Lemma step choices previous_phase index previous sample states :
 invariant previous_phase previous ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle index) 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
 invariant (LoFormalExpr.LoFormalExpr.Cycle index) states.
Proof.
 intros [old [OldRoot [OldZero _]]] Run.
 have [view _] := ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices (LoFormalExpr.LoFormalExpr.Cycle index) previous sample states Run.
 have Current := ActualRegisterLane.ActualRegisterLane.lane_current_carry view (8858%num) 7 (8605%num)
 TLBLevelZeroBindings.TLBLevelZeroBindings.level0_decl_prefix TLBLevelZeroBindings.TLBLevelZeroBindings.level0_decl_suffix old OldRoot
 TLBLevelZeroBindings.TLBLevelZeroBindings.level0_decl_split TLBLevelZeroBindings.TLBLevelZeroBindings.level0_decl_after TLBLevelZeroBindings.TLBLevelZeroBindings.level0_pending_frame.
 rewrite OldZero in Current.
 exists (ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split; [exact (ActualFlatEdgeView.ActualFlatEdgeView.view_root view)|].
 split; [exact (TLBLevelZeroEdge.TLBLevelZeroEdge.next_level_zero view)|].
 exact (TLBLevelZeroObservation.TLBLevelZeroObservation.evaluation_zero_predicate choices (LoFormalExpr.LoFormalExpr.Cycle index) previous sample false states
   (ActualFlatEdgeView.ActualFlatEdgeView.view_state view) Run (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) Current).
Qed.
Theorem run_invariant choices inputs result : generated_lo_run choices inputs = Some result ->
 invariant (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof.
 intro Run.
 eapply (ibf_successful_run_inductive_invariant choices (0%num) [::lo_module_0] inputs result invariant).
 - exact (initialize choices).
 - exact (step choices).
 - exact Run.
Qed.
Print Assumptions run_invariant.
End TLBLevelZeroHistory.
