From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel CSRIdBindings CSRIdInitial CSRIdEdge CSRIdObservation
 CSRIdSemantics ActualFlatEdgeView ActualRegisterLane IBFHistory.
Module CSRIdMArchIdHistory.










Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Definition marchid_invariant (_ : firrtl.LoFormalExpr.LoFormalExpr.formal_phase) (states : firrtl.LoCircuit.LoCircuit.circuit_state) : Prop :=
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (41907%num) (firrtl.LoCircuit.LoCircuit.current_values state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (41908%num) (firrtl.LoCircuit.LoCircuit.current_values state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (9693%num) (firrtl.LoCircuit.LoCircuit.current_values state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (41907%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (41908%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (9693%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = NutProof.CSRIdSemantics.CSRIdSemantics.zero64 /\
 Store.acc (8700%num) (firrtl.LoCircuit.LoCircuit.current_values state) = [::true].
Lemma marchid_initialize choices sample states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 marchid_invariant firrtl.LoFormalExpr.LoFormalExpr.Initial states.
Proof.
 move=> Run.
 have [s41907 [Root41907 [Current41907 Next41907]]] := NutProof.CSRIdInitial.CSRIdInitial.marchid_dut_initial_zero choices sample states Run.
 have [s41908 [Root41908 [Current41908 Next41908]]] := NutProof.CSRIdInitial.CSRIdInitial.marchid_delay_initial_zero choices sample states Run.
 have [s9693 [Root9693 [Current9693 Next9693]]] := NutProof.CSRIdInitial.CSRIdInitial.marchid_reference_initial_zero choices sample states Run.
 rewrite Root41907 in Root41908. have Equal41908 := Some_inj Root41908. subst s41908.
 rewrite Root41907 in Root9693. have Equal9693 := Some_inj Root9693. subst s9693.
 have Predicate := NutProof.CSRIdObservation.CSRIdObservation.marchid_evaluation_zero_predicate choices firrtl.LoFormalExpr.LoFormalExpr.Initial [::] sample true states s41907
 Run Root41907 Current41907 Current41908 Current9693.
 exists s41907. repeat split; assumption.
Qed.
Lemma marchid_step choices previous_phase index previous sample states :
 marchid_invariant previous_phase previous ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
 marchid_invariant (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) states.
Proof.
 move=> [old [OldRoot [_ [_ [_ [Old41907 [Old41908 [Old9693 _]]]]]]]] Run.
 have [view _] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) previous sample states Run.
 have Current41907 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (41907%num) 64 (41545%num)
 NutProof.CSRIdBindings.CSRIdBindings.marchid_dut_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.marchid_dut_decl_suffix old OldRoot
 NutProof.CSRIdBindings.CSRIdBindings.marchid_dut_decl_split NutProof.CSRIdBindings.CSRIdBindings.marchid_dut_decl_after NutProof.CSRIdBindings.CSRIdBindings.marchid_dut_pending_frame.
 rewrite Old41907 in Current41907.
 have Current41908 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (41908%num) 64 (41545%num)
 NutProof.CSRIdBindings.CSRIdBindings.marchid_delay_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.marchid_delay_decl_suffix old OldRoot
 NutProof.CSRIdBindings.CSRIdBindings.marchid_delay_decl_split NutProof.CSRIdBindings.CSRIdBindings.marchid_delay_decl_after NutProof.CSRIdBindings.CSRIdBindings.marchid_delay_pending_frame.
 rewrite Old41908 in Current41908.
 have Current9693 := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (9693%num) 64 (8903%num)
 NutProof.CSRIdBindings.CSRIdBindings.marchid_reference_decl_prefix NutProof.CSRIdBindings.CSRIdBindings.marchid_reference_decl_suffix old OldRoot
 NutProof.CSRIdBindings.CSRIdBindings.marchid_reference_decl_split NutProof.CSRIdBindings.CSRIdBindings.marchid_reference_decl_after NutProof.CSRIdBindings.CSRIdBindings.marchid_reference_pending_frame.
 rewrite Old9693 in Current9693.
 have [Next41907 [Next41908 [Next9693 Predicate]]] := NutProof.CSRIdEdge.CSRIdEdge.marchid_edge_zero view Current41907 Current41908 Current9693.
 exists (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split; first exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 repeat split; assumption.
Qed.
Theorem marchid_run_zero choices inputs result :
 generated_lo_run choices inputs = Some result ->
 marchid_invariant (firrtl.LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (firrtl.LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run.
 eapply (ibf_successful_run_inductive_invariant choices (0%num) [::lo_module_0] inputs result marchid_invariant).
 - exact (marchid_initialize choices).
 - exact (marchid_step choices).
 - exact Run.
Qed.
End CSRIdMArchIdHistory.
