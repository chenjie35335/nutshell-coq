From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutUpdated Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutUpdated Require Import EventPortSignals EventPortDelay.
From NutUpdated Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutUpdated Require Import CSRPortPlainInduct CSRPortStartup CSRPortResetRun CSRPortResetFacts CSRPortResetWarm
 CSRPortResetLift CSRPortActivity CSRPortRequestsPlain CSRPortActivePlain CSRPortPairs.
Module CSRPortPlainWalk.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPlainInduct.CSRPortPlainInduct CSRPortResetRun.CSRPortResetRun
 CSRPortResetLift.CSRPortResetLift CSRPortWindow.CSRPortWindow.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp R.eval_module.
Definition windows choices inputs
 (check:C.circuit_state -> seq C.sample -> C.circuit_state -> C.circuit_state -> C.circuit_state ->
    Store.t -> Store.t -> Prop) :=
 forall start (xs:seq C.sample) i0 i1 i2 rest older s0 s1 s2
 (v:edge_view choices (F.Cycle (size xs)) older i0 s0)
 (w:edge_view choices (F.Cycle (size xs).+1) s0 i1 s1)
 (u:edge_view choices (F.Cycle (size xs).+2) s1 i2 s2),
 ProtocolRun.initial_run choices inputs start ->
 samples inputs = cat xs (i0::i1::i2::rest) ->
 ProtocolRun.execute choices start xs older ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] (0%num) [::] older i0 false = Some s0 ->
 R.eval_module choices (F.Cycle (size xs).+1) 1 [::lo_module_0] (0%num) [::] s0 i1 false = Some s1 ->
 R.eval_module choices (F.Cycle (size xs).+2) 1 [::lo_module_0] (0%num) [::] s1 i2 false = Some s2 ->
 check start (rcons (rcons (rcons xs i0) i1) i2) s0 s1 s2 (lane_store v) (lane_store u).
Definition target (_:C.circuit_state) (_:seq C.sample) s0 s1 s2 (_ _:Store.t) :=
 conditional (Some s0) (Some s1) s2.
Lemma timing choices inputs result xs i rest :
 generated_lo_run choices inputs = Some result ->
 samples inputs = cat xs (i::rest) ->
 size xs < R.input_count inputs /\ i = sample_at inputs (size xs) /\ C.lookup 2%num (head i xs) = Some [::true].
Proof.
 move=> Run Split.
 have Count:R.input_count inputs = size xs + size (i::rest).
 { transitivity (size (samples inputs)); first by rewrite /samples size_map size_iota.
   rewrite Split. exact (mathcomp.ssreflect.seq.size_cat _ _). }
 have Bound:size xs < R.input_count inputs.
 { rewrite Count. change (size xs < size xs + (size rest).+1). by rewrite addnS ltnS leq_addr. }
 split;first exact Bound. split.
 - have Eq:=f_equal (fun ys=>nth i ys (size xs)) Split.
   change (nth i (samples inputs) (size xs) = nth i (cat xs (i::rest)) (size xs)) in Eq.
   rewrite mathcomp.ssreflect.seq.nth_cat ltnn subnn /samples (nth_map 0) in Eq; last by rewrite size_iota.
   rewrite nth_iota in Eq;last exact Bound. rewrite add0n in Eq. exact (Logic.eq_sym Eq).
 - have Pos:=leq_ltn_trans (leq0n _) Bound.
   have High:=ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run 0 Pos.
   have Hd:head i (samples inputs) = sample_at inputs 0.
   { rewrite /samples. case E:(R.input_count inputs)=>[|n];last reflexivity.
     by rewrite E in Pos. }
   rewrite Split in Hd. have Both:head i xs = sample_at inputs 0 by destruct xs.
   rewrite Both. exact High.
Qed.
Lemma extend choices start xs prev sample states :
 ProtocolRun.execute choices start xs prev ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] prev sample false = Some states ->
 ProtocolRun.execute choices start (rcons xs sample) states.
Proof.
 rewrite /ProtocolRun.execute -cats1 R.execute_samples_append add0n.
 move=> -> E.
 exact (f_equal (fun outcome:option C.circuit_state => match outcome with Some s => Some s | None => None end) E).
Qed.
Lemma inner choices inputs start tail :
 windows choices inputs target ->
 ProtocolRun.initial_run choices inputs start ->
 forall xs i0 i1 older s0 s1,
 samples inputs = cat xs (i0::i1::tail) ->
 ProtocolRun.execute choices start xs older ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] (0%num) [::] older i0 false = Some s0 ->
 R.eval_module choices (F.Cycle (size xs).+1) 1 [::lo_module_0] (0%num) [::] s0 i1 false = Some s1 ->
 Pair.quiet_samples conditional choices (size xs).+2 [::lo_module_0] (0%num) tail (Some s0) s1.
Proof.
 move=> All Init. elim:tail=>[|i2 rest IH] xs i0 i1 older s0 s1 Split Trace EX Mid;first exact Logic.I.
 move=> s2 WB. split.
 - have [v _]:=successful_edge_view _ _ _ _ _ EX.
   have [w _]:=successful_edge_view _ _ _ _ _ Mid.
   have [u _]:=successful_edge_view _ _ _ _ _ WB.
   exact (All _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB).
 - have Next:=IH (rcons xs i0) i1 i2 s0 s1 s2.
   rewrite size_rcons in Next. apply Next.
   + by rewrite -cats1 -mathcomp.ssreflect.seq.catA.
   + exact (extend _ _ _ _ _ _ Trace EX).
   + exact Mid.
   + exact WB.
Qed.
Lemma start_req older prev choices phase before sample flag states :
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] before sample flag = Some states ->
 Warm.idle states -> cold (values older) = true ->
 requests3 older prev states.
Proof.
 move=> Eval Idle Cold.
 have [st [te snap]]:=S.evaluated _ _ _ _ _ _ Eval.
 have Z:=Idle st (S.root snap).
 have Off:CSRPortData.CSRPortData.active (C.current_values st) 11610%num = false.
 { unfold CSRPortData.CSRPortData.active. case E:(is_zero (Store.acc 11610%num (C.current_values st)));first reflexivity.
   have H:=EventPortCommit.EventPortCommit.from_reference snap E.
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Z) H))). }
 have Inactive:CSRPortActivity.CSRPortActivity.inactive (values older) (C.current_values st).
 { split;first exact Off. move:Cold. case:(values older)=>[x|].
   - move=> Boot. left. exact Boot.
   - move=>_. exact Logic.I. }
 unfold requests3,monitored. rewrite (S.root snap).
 exact (conj (ActiveRelaxed.silence _ _ Inactive)
   (conj (ActiveAddr.silence _ _ Inactive) (ActiveConfig.silence _ _ Inactive))).
Qed.
Theorem walk choices inputs result :
 generated_lo_run choices inputs = Some result -> 0 < R.input_count inputs ->
 windows choices inputs target ->
 Pair.protocol conditional choices (0%num) [::lo_module_0] inputs.
Proof.
 move=> Run Pos All id ports statements Found trace init Start.
 have High:=ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run 0 Pos.
 unfold trace in Start |- *. clear trace.
 case Count:(R.input_count inputs)=>[|n];first by rewrite Count in Pos.
 rewrite Count in Start.
 change (R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] (sample_at inputs 0) true = Some init) in Start.
 have Init:ProtocolRun.initial_run choices inputs init.
 { rewrite /ProtocolRun.initial_run /samples Count. exact Start. }
 change (conditional None None init /\
    Pair.quiet_samples conditional choices 0 [::lo_module_0] (0%num)
      (sample_at inputs 0 :: map (sample_at inputs) (iota 1 n)) None init).
 have [st [Root Dist]]:=CSRPortResetFacts.CSRPortResetFacts.sample_reset _ _ _ _ _ _ _ Start High.
 have [Idle More]:=Warm.startup choices _ _ Start.
 split;first exact (start_req None None _ _ _ _ _ _ Start Idle Logic.eq_refl).
 move=> first Eval0.
 have [Idle0 Second]:=More _ _ Eval0.
 split;first (move=> _;exact (start_req None (Some init) _ _ _ _ _ _ Eval0 Idle0 Logic.eq_refl)).
 case:n Count=>[|n] Count;first exact Logic.I.
 move=> second Eval1.
 have Cold:cold (values (Some init)) = true by rewrite /values Root; exact (proj1 Dist).
 split;first (move=> _;exact (start_req (Some init) (Some first) _ _ _ _ _ _ Eval1 (Second _ _ Eval1) Cold)).
 exact (inner choices inputs init (map (sample_at inputs) (iota 2 n)) All Init
    [::] (sample_at inputs 0) (sample_at inputs 1) init first second
    ltac:(by rewrite /samples Count) Logic.eq_refl Eval0 Eval1).
Qed.
Print Assumptions timing.
Print Assumptions walk.
End CSRPortPlainWalk.
