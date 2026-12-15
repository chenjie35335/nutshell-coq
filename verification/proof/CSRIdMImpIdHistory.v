From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel CSRIdBindings CSRIdInitial CSRIdEdge CSRIdObservation
 CSRIdSemantics ActualFlatEdgeView ActualRegisterLane IBFHistory.
Module CSRIdMImpIdHistory.










Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Definition mimpid_invariant (_ : firrtl.LoFormalExpr.LoFormalExpr.formal_phase) (states : firrtl.LoCircuit.LoCircuit.circuit_state) : Prop :=
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (41905%num) (firrtl.LoCircuit.LoCircuit.current_values state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (41906%num) (firrtl.LoCircuit.LoCircuit.current_values state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (9691%num) (firrtl.LoCircuit.LoCircuit.current_values state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (41905%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (41906%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (9691%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (8698%num) (firrtl.LoCircuit.LoCircuit.current_values state) = [::true].
Lemma mimpid_initialize choices sample states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 mimpid_invariant firrtl.LoFormalExpr.LoFormalExpr.Initial states.
Proof.
 move=> Run.
 have [s41905 [Root41905 [Current41905 Next41905]]] := NutProof.CSRIdInitial.CSRIdInitial.mimpid_dut_initial_zero choices sample states Run.
 have [s41906 [Root41906 [Current41906 Next41906]]] := NutProof.CSRIdInitial.CSRIdInitial.mimpid_delay_initial_zero choices sample states Run.
 have [s9691 [Root9691 [Current9691 Next9691]]] := NutProof.CSRIdInitial.CSRIdInitial.mimpid_reference_initial_zero choices sample states Run.
 rewrite Root41905 in Root41906. have Equal41906 := Some_inj Root41906. subst s41906.
 rewrite Root41905 in Root9691. have Equal9691 := Some_inj Root9691. subst s9691.
 have Predicate := NutProof.CSRIdObservation.CSRIdObservation.mimpid_evaluation_zero_predicate choices firrtl.LoFormalExpr.LoFormalExpr.Initial [::] sample true states s41905
 Run Root41905 Current41905 Current41906 Current9691.
 exists s41905. repeat split; assumption.
Qed.
Lemma mimpid_step choices previous_phase index previous sample states :
 mimpid_invariant previous_phase previous ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
 mimpid_invariant (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) states.
Proof.
 move=> [old [OldRoot [_ [_ [_ [Old41905 [Old41906 [Old9691 _]]]]]]]] Run.
 have [view _] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) previous sample states Run.
 have Current41905 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (41905%num) 64 (41545%num)
 NutProof.CSRIdBindings.CSRIdBindings.mimpid_dut_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.mimpid_dut_decl_suffix old OldRoot
 NutProof.CSRIdBindings.CSRIdBindings.mimpid_dut_decl_split NutProof.CSRIdBindings.CSRIdBindings.mimpid_dut_decl_after NutProof.CSRIdBindings.CSRIdBindings.mimpid_dut_pending_frame.
 rewrite Old41905 in Current41905.
 have Current41906 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (41906%num) 64 (41545%num)
 NutProof.CSRIdBindings.CSRIdBindings.mimpid_delay_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.mimpid_delay_decl_suffix old OldRoot
 NutProof.CSRIdBindings.CSRIdBindings.mimpid_delay_decl_split NutProof.CSRIdBindings.CSRIdBindings.mimpid_delay_decl_after NutProof.CSRIdBindings.CSRIdBindings.mimpid_delay_pending_frame.
 rewrite Old41906 in Current41906.
 have Current9691 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (9691%num) 64 (8903%num)
 NutProof.CSRIdBindings.CSRIdBindings.mimpid_reference_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.mimpid_reference_decl_suffix old OldRoot
 NutProof.CSRIdBindings.CSRIdBindings.mimpid_reference_decl_split NutProof.CSRIdBindings.CSRIdBindings.mimpid_reference_decl_after NutProof.CSRIdBindings.CSRIdBindings.mimpid_reference_pending_frame.
 rewrite Old9691 in Current9691.
 have [Next41905 [Next41906 [Next9691 Predicate]]] := NutProof.CSRIdEdge.CSRIdEdge.mimpid_edge_zero view Current41905 Current41906 Current9691.
 exists (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split; first exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 repeat split; assumption.
Qed.
Theorem mimpid_run_zero choices inputs result :
 generated_lo_run choices inputs = Some result ->
 mimpid_invariant (firrtl.LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (firrtl.LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run.
 eapply (ibf_successful_run_inductive_invariant choices (0%num) [::lo_module_0] inputs result mimpid_invariant).
 - exact (mimpid_initialize choices).
 - exact (mimpid_step choices).
 - exact Run.
Qed.
End CSRIdMImpIdHistory.
