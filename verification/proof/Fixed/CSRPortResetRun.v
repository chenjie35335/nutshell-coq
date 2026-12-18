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
Module CSRPortResetRun.
Import ActualFlatEdgeView CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData CSRPortResetFacts.CSRPortResetFacts.
Module Warm := CSRPortResetWarm.CSRPortResetWarm.
Module Pair := CSRPortPairs.CSRPortPairs.
Definition values (prev:option C.circuit_state) :=
 match prev with None => None | Some xs => option_map C.current_values (C.state_at [::] xs) end.
Definition ready q p s :=
 control q p s /\ (is_zero (Store.acc (9959%num) s) = false -> cold p = false).
Definition gate older prev states :=
 match C.state_at [::] states with
 | None => False
 | Some st => ready (values older) (values prev) (C.current_values st)
 end.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp R.eval_module.
Lemma early older prev states st b :
 C.state_at [::] states = Some st -> distribution b (C.current_values st) ->
 Warm.idle states -> cold (values older) = true -> cold (values prev) = true ->
 (values prev = None -> b = true) -> gate older prev states.
Proof.
 move=> Root [Reset [Master [Sync Commit]]] Idle Q P Initial.
 rewrite /gate Root. split.
 - split; first by move=> _.
   split; first by rewrite Reset.
   split; first by move=> _.
   split; first by rewrite Sync.
   by rewrite Reset Master.
 - by rewrite (Commit (Idle st Root)).
Qed.
Lemma ordinary choices inputs result :
 generated_lo_run choices inputs = Some result ->
 forall remaining k older prev, R.input_count inputs = k + remaining ->
 0 < k -> cold (values (Some prev)) = false ->
 Pair.quiet_samples gate choices k [::lo_module_0] (0%num)
   (map (sample_at inputs) (iota k remaining)) older prev.
Proof.
 move=> Run. elim=> [|n IH] k older prev Count Pos Prior; first exact I.
 move=> states Eval.
 have Bound : k < R.input_count inputs by rewrite Count addnS ltnS leq_addr.
 have Low := ResetExecution.ResetExecution.actual_reset_samples choices inputs result Run k Bound.
 rewrite (negbTE (lt0n_neq0 Pos)) in Low.
 have [st [Root [Reset [Master [Sync _]]]]] :=
   sample_reset choices (F.Cycle k) prev (sample_at inputs k) false states false Eval Low.
 split.
 - rewrite /gate Root. split; last exact (fun _ => Prior).
   split; first by rewrite Reset.
   split.
   + move=> Empty. rewrite Empty in Prior. discriminate Prior.
   split; first by rewrite Prior.
   split; first exact (fun _ => Prior).
   exact (Logic.eq_trans Master (Logic.eq_sym Reset)).
 - apply (IH k.+1 (Some prev) states).
   + by rewrite Count addnS addSn.
   + exact (ltn0Sn k).
   + rewrite /values Root. exact Reset.
Qed.
Lemma positive_protocol choices inputs result :
 generated_lo_run choices inputs = Some result -> 0 < R.input_count inputs ->
 Pair.protocol gate choices (0%num) [::lo_module_0] inputs.
Proof.
 move=> Run Pos id ports statements Found trace init Start.
 have High := ResetExecution.ResetExecution.actual_reset_samples choices inputs result Run 0 Pos.
 unfold trace in Start |- *. clear trace.
 case Count:(R.input_count inputs) => [|n]; first by rewrite Count in Pos.
 rewrite Count in Start.
 change (R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] (sample_at inputs 0) true = Some init) in Start.
 change (gate None None init /\ Pair.quiet_samples gate choices 0 [::lo_module_0] (0%num)
     (sample_at inputs 0 :: map (sample_at inputs) (iota 1 n)) None init).
 have [i [InitRoot DistI]] := sample_reset choices F.Initial [::] (sample_at inputs 0) true init true Start High.
 have [IdleI More] := Warm.startup choices _ _ Start.
 split; first exact (early None None _ _ true InitRoot DistI IdleI Logic.eq_refl Logic.eq_refl (fun _=>Logic.eq_refl)).
 move=> first Eval0.
 change (R.eval_module choices (F.Cycle 0) 1 [::lo_module_0] (0%num) [::] init (sample_at inputs 0) false = Some first) in Eval0.
 have [Idle0 Second] := More _ _ Eval0.
 have [z [Root0 Dist0]] := sample_reset choices (F.Cycle 0) init (sample_at inputs 0) false first true Eval0 High.
 have CI : cold (values (Some init)) = true by rewrite /values InitRoot; exact (proj1 DistI).
 split; first exact (early None (Some init) _ _ true Root0 Dist0 Idle0 Logic.eq_refl CI (fun _=>Logic.eq_refl)).
 clear Pos. case: n Count => [|m] Count; first exact I.
 move=> second Eval1.
 have Bound : 1 < R.input_count inputs by rewrite Count.
 have Low := ResetExecution.ResetExecution.actual_reset_samples choices inputs result Run 1 Bound.
 have [t [Root1 Dist1]] := sample_reset choices (F.Cycle 1) first (sample_at inputs 1) false second false Eval1 Low.
 have C0 : cold (values (Some first)) = true by rewrite /values Root0; exact (proj1 Dist0).
 split.
 - apply (early (Some init) (Some first) _ _ false Root1 Dist1 (Second _ _ Eval1) CI C0).
   by rewrite /values Root0.
 - apply (ordinary choices inputs result Run m 2 (Some first) second Count Logic.eq_refl).
   rewrite /values Root1. exact (proj1 Dist1).
Qed.
Lemma empty_disabled choices inputs result :
 generated_lo_run choices inputs = Some result -> R.input_count inputs = 0 ->
 exists state, C.state_at [::] (C.final_state result) = Some state /\
  is_zero (Store.acc (9959%num) (C.current_values state)) = true.
Proof.
 move=> Run Empty.
 have [initial [Start End]] := successful_run_exact_samples choices 0%num [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts inputs result nutcore_top_lookup
   (ResetExecution.ResetExecution.generated_run_original choices inputs result Run).
 have [st [te Snap]] := S.evaluated _ _ _ _ _ _ Start.
 have First := proj1 (Warm.startup choices _ _ Start).
 rewrite /samples Empty in End.
 change (Some initial = Some (C.final_state result)) in End.
 rewrite -(Some_inj End). exists st. split; first exact (S.root Snap).
 exact (rooted Snap (First st (S.root Snap))).
Qed.
Print Assumptions positive_protocol.
Print Assumptions empty_disabled.
End CSRPortResetRun.
