From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel CSRIdBindings CSRIdInitial CSRIdEdge CSRIdObservation
 CSRIdSemantics ActualFlatEdgeView ActualRegisterLane IBFHistory.
Module CSRIdHistory.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module A := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module B := CSRIdBindings.CSRIdBindings.
Module I := CSRIdInitial.CSRIdInitial.
Module E := CSRIdEdge.CSRIdEdge.
Module O := CSRIdObservation.CSRIdObservation.
Module Z := CSRIdSemantics.CSRIdSemantics.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Definition mhartid_invariant (_ : F.formal_phase) (states : C.circuit_state) : Prop :=
 exists state, C.state_at [::] states = Some state /\
 Store.acc (41903%num) (C.current_values state) = Z.zero64 /\
 Store.acc (41904%num) (C.current_values state) = Z.zero64 /\
 Store.acc (9689%num) (C.current_values state) = Z.zero64 /\
 Store.acc (41903%num) (C.next_registers state) = Z.zero64 /\
 Store.acc (41904%num) (C.next_registers state) = Z.zero64 /\
 Store.acc (9689%num) (C.next_registers state) = Z.zero64 /\
 Store.acc (8696%num) (C.current_values state) = [::true].
Lemma mhartid_initialize choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 mhartid_invariant F.Initial states.
Proof.
 move=> Run.
 have [s41903 [Root41903 [Current41903 Next41903]]] := I.mhartid_dut_initial_zero choices sample states Run.
 have [s41904 [Root41904 [Current41904 Next41904]]] := I.mhartid_delay_initial_zero choices sample states Run.
 have [s9689 [Root9689 [Current9689 Next9689]]] := I.mhartid_reference_initial_zero choices sample states Run.
 rewrite Root41903 in Root41904. have Equal41904 := Some_inj Root41904. subst s41904.
 rewrite Root41903 in Root9689. have Equal9689 := Some_inj Root9689. subst s9689.
 have Predicate := O.mhartid_evaluation_zero_predicate choices F.Initial [::] sample true states s41903
 Run Root41903 Current41903 Current41904 Current9689.
 exists s41903. repeat split; assumption.
Qed.
Lemma mhartid_step choices previous_phase index previous sample states :
 mhartid_invariant previous_phase previous ->
 R.eval_module choices (F.Cycle index) 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
 mhartid_invariant (F.Cycle index) states.
Proof.
 move=> [old [OldRoot [_ [_ [_ [Old41903 [Old41904 [Old9689 _]]]]]]]] Run.
 have [view _] := A.successful_edge_view choices (F.Cycle index) previous sample states Run.
 have Current41903 := L.lane_current_carry view (41903%num) 64 (41545%num)
 B.mhartid_dut_decl_prefix B.mhartid_dut_decl_suffix old OldRoot
 B.mhartid_dut_decl_split B.mhartid_dut_decl_after B.mhartid_dut_pending_frame.
 rewrite Old41903 in Current41903.
 have Current41904 := L.lane_current_carry view (41904%num) 64 (41545%num)
 B.mhartid_delay_decl_prefix B.mhartid_delay_decl_suffix old OldRoot
 B.mhartid_delay_decl_split B.mhartid_delay_decl_after B.mhartid_delay_pending_frame.
 rewrite Old41904 in Current41904.
 have Current9689 := L.lane_current_carry view (9689%num) 64 (8903%num)
 B.mhartid_reference_decl_prefix B.mhartid_reference_decl_suffix old OldRoot
 B.mhartid_reference_decl_split B.mhartid_reference_decl_after B.mhartid_reference_pending_frame.
 rewrite Old9689 in Current9689.
 have [Next41903 [Next41904 [Next9689 Predicate]]] := E.mhartid_edge_zero view Current41903 Current41904 Current9689.
 exists (A.view_state view). split; first exact (A.view_root view).
 repeat split; assumption.
Qed.
Theorem mhartid_run_zero choices inputs result :
 generated_lo_run choices inputs = Some result ->
 mhartid_invariant (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run.
 eapply (ibf_successful_run_inductive_invariant choices (0%num) [::lo_module_0] inputs result mhartid_invariant).
 - exact (mhartid_initialize choices).
 - exact (mhartid_step choices).
 - exact Run.
Qed.
Definition mimpid_invariant (_ : F.formal_phase) (states : C.circuit_state) : Prop :=
 exists state, C.state_at [::] states = Some state /\
 Store.acc (41905%num) (C.current_values state) = Z.zero64 /\
 Store.acc (41906%num) (C.current_values state) = Z.zero64 /\
 Store.acc (9691%num) (C.current_values state) = Z.zero64 /\
 Store.acc (41905%num) (C.next_registers state) = Z.zero64 /\
 Store.acc (41906%num) (C.next_registers state) = Z.zero64 /\
 Store.acc (9691%num) (C.next_registers state) = Z.zero64 /\
 Store.acc (8698%num) (C.current_values state) = [::true].
Lemma mimpid_initialize choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 mimpid_invariant F.Initial states.
Proof.
 move=> Run.
 have [s41905 [Root41905 [Current41905 Next41905]]] := I.mimpid_dut_initial_zero choices sample states Run.
 have [s41906 [Root41906 [Current41906 Next41906]]] := I.mimpid_delay_initial_zero choices sample states Run.
 have [s9691 [Root9691 [Current9691 Next9691]]] := I.mimpid_reference_initial_zero choices sample states Run.
 rewrite Root41905 in Root41906. have Equal41906 := Some_inj Root41906. subst s41906.
 rewrite Root41905 in Root9691. have Equal9691 := Some_inj Root9691. subst s9691.
 have Predicate := O.mimpid_evaluation_zero_predicate choices F.Initial [::] sample true states s41905
 Run Root41905 Current41905 Current41906 Current9691.
 exists s41905. repeat split; assumption.
Qed.
Lemma mimpid_step choices previous_phase index previous sample states :
 mimpid_invariant previous_phase previous ->
 R.eval_module choices (F.Cycle index) 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
 mimpid_invariant (F.Cycle index) states.
Proof.
 move=> [old [OldRoot [_ [_ [_ [Old41905 [Old41906 [Old9691 _]]]]]]]] Run.
 have [view _] := A.successful_edge_view choices (F.Cycle index) previous sample states Run.
 have Current41905 := L.lane_current_carry view (41905%num) 64 (41545%num)
 B.mimpid_dut_decl_prefix B.mimpid_dut_decl_suffix old OldRoot
 B.mimpid_dut_decl_split B.mimpid_dut_decl_after B.mimpid_dut_pending_frame.
 rewrite Old41905 in Current41905.
 have Current41906 := L.lane_current_carry view (41906%num) 64 (41545%num)
 B.mimpid_delay_decl_prefix B.mimpid_delay_decl_suffix old OldRoot
 B.mimpid_delay_decl_split B.mimpid_delay_decl_after B.mimpid_delay_pending_frame.
 rewrite Old41906 in Current41906.
 have Current9691 := L.lane_current_carry view (9691%num) 64 (8903%num)
 B.mimpid_reference_decl_prefix B.mimpid_reference_decl_suffix old OldRoot
 B.mimpid_reference_decl_split B.mimpid_reference_decl_after B.mimpid_reference_pending_frame.
 rewrite Old9691 in Current9691.
 have [Next41905 [Next41906 [Next9691 Predicate]]] := E.mimpid_edge_zero view Current41905 Current41906 Current9691.
 exists (A.view_state view). split; first exact (A.view_root view).
 repeat split; assumption.
Qed.
Theorem mimpid_run_zero choices inputs result :
 generated_lo_run choices inputs = Some result ->
 mimpid_invariant (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run.
 eapply (ibf_successful_run_inductive_invariant choices (0%num) [::lo_module_0] inputs result mimpid_invariant).
 - exact (mimpid_initialize choices).
 - exact (mimpid_step choices).
 - exact Run.
Qed.
Definition marchid_invariant (_ : F.formal_phase) (states : C.circuit_state) : Prop :=
 exists state, C.state_at [::] states = Some state /\
 Store.acc (41907%num) (C.current_values state) = Z.zero64 /\
 Store.acc (41908%num) (C.current_values state) = Z.zero64 /\
 Store.acc (9693%num) (C.current_values state) = Z.zero64 /\
 Store.acc (41907%num) (C.next_registers state) = Z.zero64 /\
 Store.acc (41908%num) (C.next_registers state) = Z.zero64 /\
 Store.acc (9693%num) (C.next_registers state) = Z.zero64 /\
 Store.acc (8700%num) (C.current_values state) = [::true].
Lemma marchid_initialize choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 marchid_invariant F.Initial states.
Proof.
 move=> Run.
 have [s41907 [Root41907 [Current41907 Next41907]]] := I.marchid_dut_initial_zero choices sample states Run.
 have [s41908 [Root41908 [Current41908 Next41908]]] := I.marchid_delay_initial_zero choices sample states Run.
 have [s9693 [Root9693 [Current9693 Next9693]]] := I.marchid_reference_initial_zero choices sample states Run.
 rewrite Root41907 in Root41908. have Equal41908 := Some_inj Root41908. subst s41908.
 rewrite Root41907 in Root9693. have Equal9693 := Some_inj Root9693. subst s9693.
 have Predicate := O.marchid_evaluation_zero_predicate choices F.Initial [::] sample true states s41907
 Run Root41907 Current41907 Current41908 Current9693.
 exists s41907. repeat split; assumption.
Qed.
Lemma marchid_step choices previous_phase index previous sample states :
 marchid_invariant previous_phase previous ->
 R.eval_module choices (F.Cycle index) 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
 marchid_invariant (F.Cycle index) states.
Proof.
 move=> [old [OldRoot [_ [_ [_ [Old41907 [Old41908 [Old9693 _]]]]]]]] Run.
 have [view _] := A.successful_edge_view choices (F.Cycle index) previous sample states Run.
 have Current41907 := L.lane_current_carry view (41907%num) 64 (41545%num)
 B.marchid_dut_decl_prefix B.marchid_dut_decl_suffix old OldRoot
 B.marchid_dut_decl_split B.marchid_dut_decl_after B.marchid_dut_pending_frame.
 rewrite Old41907 in Current41907.
 have Current41908 := L.lane_current_carry view (41908%num) 64 (41545%num)
 B.marchid_delay_decl_prefix B.marchid_delay_decl_suffix old OldRoot
 B.marchid_delay_decl_split B.marchid_delay_decl_after B.marchid_delay_pending_frame.
 rewrite Old41908 in Current41908.
 have Current9693 := L.lane_current_carry view (9693%num) 64 (8903%num)
 B.marchid_reference_decl_prefix B.marchid_reference_decl_suffix old OldRoot
 B.marchid_reference_decl_split B.marchid_reference_decl_after B.marchid_reference_pending_frame.
 rewrite Old9693 in Current9693.
 have [Next41907 [Next41908 [Next9693 Predicate]]] := E.marchid_edge_zero view Current41907 Current41908 Current9693.
 exists (A.view_state view). split; first exact (A.view_root view).
 repeat split; assumption.
Qed.
Theorem marchid_run_zero choices inputs result :
 generated_lo_run choices inputs = Some result ->
 marchid_invariant (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run.
 eapply (ibf_successful_run_inductive_invariant choices (0%num) [::lo_module_0] inputs result marchid_invariant).
 - exact (marchid_initialize choices).
 - exact (marchid_step choices).
 - exact Run.
Qed.
Definition mvendorid_invariant (_ : F.formal_phase) (states : C.circuit_state) : Prop :=
 exists state, C.state_at [::] states = Some state /\
 Store.acc (41909%num) (C.current_values state) = Z.zero64 /\
 Store.acc (41910%num) (C.current_values state) = Z.zero64 /\
 Store.acc (9695%num) (C.current_values state) = Z.zero64 /\
 Store.acc (41909%num) (C.next_registers state) = Z.zero64 /\
 Store.acc (41910%num) (C.next_registers state) = Z.zero64 /\
 Store.acc (9695%num) (C.next_registers state) = Z.zero64 /\
 Store.acc (8702%num) (C.current_values state) = [::true].
Lemma mvendorid_initialize choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 mvendorid_invariant F.Initial states.
Proof.
 move=> Run.
 have [s41909 [Root41909 [Current41909 Next41909]]] := I.mvendorid_dut_initial_zero choices sample states Run.
 have [s41910 [Root41910 [Current41910 Next41910]]] := I.mvendorid_delay_initial_zero choices sample states Run.
 have [s9695 [Root9695 [Current9695 Next9695]]] := I.mvendorid_reference_initial_zero choices sample states Run.
 rewrite Root41909 in Root41910. have Equal41910 := Some_inj Root41910. subst s41910.
 rewrite Root41909 in Root9695. have Equal9695 := Some_inj Root9695. subst s9695.
 have Predicate := O.mvendorid_evaluation_zero_predicate choices F.Initial [::] sample true states s41909
 Run Root41909 Current41909 Current41910 Current9695.
 exists s41909. repeat split; assumption.
Qed.
Lemma mvendorid_step choices previous_phase index previous sample states :
 mvendorid_invariant previous_phase previous ->
 R.eval_module choices (F.Cycle index) 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
 mvendorid_invariant (F.Cycle index) states.
Proof.
 move=> [old [OldRoot [_ [_ [_ [Old41909 [Old41910 [Old9695 _]]]]]]]] Run.
 have [view _] := A.successful_edge_view choices (F.Cycle index) previous sample states Run.
 have Current41909 := L.lane_current_carry view (41909%num) 64 (41545%num)
 B.mvendorid_dut_decl_prefix B.mvendorid_dut_decl_suffix old OldRoot
 B.mvendorid_dut_decl_split B.mvendorid_dut_decl_after B.mvendorid_dut_pending_frame.
 rewrite Old41909 in Current41909.
 have Current41910 := L.lane_current_carry view (41910%num) 64 (41545%num)
 B.mvendorid_delay_decl_prefix B.mvendorid_delay_decl_suffix old OldRoot
 B.mvendorid_delay_decl_split B.mvendorid_delay_decl_after B.mvendorid_delay_pending_frame.
 rewrite Old41910 in Current41910.
 have Current9695 := L.lane_current_carry view (9695%num) 64 (8903%num)
 B.mvendorid_reference_decl_prefix B.mvendorid_reference_decl_suffix old OldRoot
 B.mvendorid_reference_decl_split B.mvendorid_reference_decl_after B.mvendorid_reference_pending_frame.
 rewrite Old9695 in Current9695.
 have [Next41909 [Next41910 [Next9695 Predicate]]] := E.mvendorid_edge_zero view Current41909 Current41910 Current9695.
 exists (A.view_state view). split; first exact (A.view_root view).
 repeat split; assumption.
Qed.
Theorem mvendorid_run_zero choices inputs result :
 generated_lo_run choices inputs = Some result ->
 mvendorid_invariant (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run.
 eapply (ibf_successful_run_inductive_invariant choices (0%num) [::lo_module_0] inputs result mvendorid_invariant).
 - exact (mvendorid_initialize choices).
 - exact (mvendorid_step choices).
 - exact Run.
Qed.
End CSRIdHistory.
