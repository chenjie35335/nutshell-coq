From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import IBFHistory.
From NutFixed Require Import UpdatedStatic ResetExecution RegisterEdge CheckerSnapshot CheckerRows
 CSRRegister X0Logic X0Derivation X0Certificate X0Observation.

Module X0History.
Import X0Logic.X0Logic X0Derivation.X0Derivation X0Certificate.X0Certificate.
Lemma row : List.In Q.RF_next_0 Q.rows.
Proof. do 70 right. by left. Qed.
Definition invariant choices phase states :=
 exists state, C.state_at [::] states = Some state /\
 Store.acc 11599%num (C.next_registers state) = zeros 64 /\
 Q.property Q.RF_next_0 choices phase states.

Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending S.table S.base TE.vtyp.
Lemma evaluation choices phase previous sample (resetting:bool) states :
 (match (if resetting then None else C.state_at [::] previous) with
  | None => True | Some p => Store.acc 11599%num (C.next_registers p) = zeros 64 end) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num)
   [::] previous sample resetting = Some states ->
 invariant choices phase states.
Proof.
 move=> Prev Eval.
 have [actual [Root [start [initial [env [Init [Frame [_ Next]]]]]]]] :=
   RegisterEdge.RegisterEdge.evaluated _ _ _ _ _ _ Eval.
 have [state [te Snap]] := S.evaluated _ _ _ _ _ _ Eval.
 rewrite (S.root Snap) in Root. have Eq := Some_inj Root. subst actual.
 have [AtStart AtInit] := CSRRegister.CSRRegister.initialize_zero choices phase [::]
   lo_module_0_stmts (if resetting then None else C.state_at [::] previous)
   _ _ _ start initial _ _ _ _ _ _ bound Prev Init.
 have Current := Logic.eq_trans (Frame _ preserved) AtStart.
 have [Equal Feedback] := X0Observation.X0Observation.operands Snap Current.
 exists state. split; first exact (S.root Snap). split.
 - destruct resetting.
   + by rewrite Next.
   + have [known [raw [Drives Fits]]] := Next.
     exact (next_zero choices phase [::] _ known _ env initial raw _ _ _ _ _ _ _ bound
       Drives Fits Logic.eq_refl (Feedback env)).
 - apply (Q.from_operands Snap Q.RF_next_0 row). move=> _. exact Equal.
Qed.

Theorem run choices inputs result :
 generated_lo_run choices inputs = Some result ->
 invariant choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run.
 apply (ibf_successful_run_inductive_invariant choices (0%num) [::lo_module_0] inputs result
   (invariant choices)); last exact (ResetExecution.ResetExecution.generated_run_original _ _ _ Run).
 - move=> sample states Eval. exact (evaluation choices F.Initial [::] sample true states I Eval).
 - move=> phase index prev sample states [p [Root [Before _]]] Eval.
   apply (evaluation choices (F.Cycle index) prev sample false states); last exact Eval.
   by rewrite Root.
Qed.
End X0History.

Theorem lo_assert_backend_wbu_checker_checker_assert_11_76_from_run : forall choices inputs result,
 generated_lo_run choices inputs = Some result ->
 lo_assert_backend_wbu_checker_checker_assert_11_76 choices
    (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run.
 have [_ [_ [_ H]]] := X0History.run choices inputs result Run.
 exact H.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_11_76_from_run.
Theorem lo_assert_backend_wbu_checker_checker_assert_11_76_valid : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_11_76 choices
    (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof. move=> choices inputs result Run _. exact (lo_assert_backend_wbu_checker_checker_assert_11_76_from_run choices inputs result Run). Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_11_76_valid.
