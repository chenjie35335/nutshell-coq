From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutFixed Require Import CSRPortResetFacts CSRPortResetWarm CSRPortPairs.
From NutFixed Require Import CSRPortResetLift CSRPortActivity.
Module CSRPortStartup.
Import ActualFlatEdgeView CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData CSRPortResetFacts.CSRPortResetFacts
 CSRPortResetLift.CSRPortResetLift CSRPortActivity.CSRPortActivity.
Module Warm := CSRPortResetWarm.CSRPortResetWarm.
Module Pair := CSRPortPairs.CSRPortPairs.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp R.eval_module.
Lemma early issue older prev choices phase before sample flag states :
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] before sample flag = Some states ->
 Warm.idle states -> cold (CSRPortResetRun.CSRPortResetRun.values older) = true ->
 monitored (active_requests issue) older prev states.
Proof.
 move=> Eval Idle Cold.
 have [state [te snap]] := S.evaluated choices phase before sample flag states Eval.
 have Z := Idle state (S.root snap).
 have Off : active (C.current_values state) (11610%num) = false.
 { unfold active. case E:(is_zero (Store.acc (11610%num) (C.current_values state))); first reflexivity.
   have H := EventPortCommit.EventPortCommit.from_reference snap E.
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Z) H))). }
 rewrite /monitored (S.root snap). move=> Live. apply False_rect. apply Live. split; first exact Off.
 move: Cold. case:(CSRPortResetRun.CSRPortResetRun.values older) => [x|].
 - move=> Boot. left. exact Boot.
 - move=> _. exact I.
Qed.
Lemma short_run issue choices inputs result :
 generated_lo_run choices inputs = Some result -> R.input_count inputs <= 2 ->
 protocol issue choices inputs.
Proof.
 move=> Run Short Pos id ports statements Found trace init Start.
 have High := ResetExecution.ResetExecution.actual_reset_samples choices inputs result Run 0 Pos.
 unfold trace in Start |- *. clear trace.
 case Count:(R.input_count inputs) => [|n]; first by rewrite Count in Pos.
 rewrite Count in Start Short.
 change (R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] (sample_at inputs 0) true = Some init) in Start.
 change (monitored (active_requests issue) None None init /\
   Pair.quiet_samples (monitored (active_requests issue)) choices 0 [::lo_module_0] (0%num)
     (sample_at inputs 0 :: map (sample_at inputs) (iota 1 n)) None init).
 have [i [InitRoot DistI]] := sample_reset choices F.Initial [::] (sample_at inputs 0) true init true Start High.
 have [IdleI More] := Warm.startup choices _ _ Start.
 split; first exact (early issue None None _ _ _ _ _ _ Start IdleI Logic.eq_refl).
 move=> first Eval0.
 change (R.eval_module choices (F.Cycle 0) 1 [::lo_module_0] (0%num) [::] init (sample_at inputs 0) false = Some first) in Eval0.
 have [Idle0 Second] := More _ _ Eval0.
 split; first exact (early issue None (Some init) _ _ _ _ _ _ Eval0 Idle0 Logic.eq_refl).
 clear Pos Count. case: n Short => [|[|m]] Short; first exact I; last discriminate Short.
 move=> second Eval1.
 have CI : cold (CSRPortResetRun.CSRPortResetRun.values (Some init)) = true
   by rewrite /CSRPortResetRun.CSRPortResetRun.values InitRoot; exact (proj1 DistI).
 exact (conj (early issue (Some init) (Some first) _ _ _ _ _ _ Eval1 (Second _ _ Eval1) CI) I).
Qed.
Print Assumptions short_run.
End CSRPortStartup.
