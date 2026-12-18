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

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import CSRPortPlainInduct CSRPortStartup CSRPortResetRun CSRPortResetFacts CSRPortResetWarm
 CSRPortResetLift CSRPortActivity CSRPortRequestsPlain CSRPortActivePlain CSRPortPairs.
From NutFixed Require Import CSRPortPlainWalk.
Module CSRPortGroupWalk.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPlainInduct.CSRPortPlainInduct CSRPortResetRun.CSRPortResetRun
 CSRPortResetLift.CSRPortResetLift CSRPortWindow.CSRPortWindow.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp R.eval_module.
Import CSRPortPlainWalk.CSRPortPlainWalk.
Section Group.
Variable issue : option Store.t -> Store.t -> Prop.
Hypothesis idle : forall q s, CSRPortActivity.CSRPortActivity.inactive q s -> issue q s.
Definition check (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) (x y:Store.t) := issue (Some x) y.
Lemma inner choices inputs start tail :
 windows choices inputs check ->
 ProtocolRun.initial_run choices inputs start ->
 forall xs i0 i1 older s0 s1,
 samples inputs = cat xs (i0::i1::tail) ->
 ProtocolRun.execute choices start xs older ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] (0%num) [::] older i0 false = Some s0 ->
 R.eval_module choices (F.Cycle (size xs).+1) 1 [::lo_module_0] (0%num) [::] s0 i1 false = Some s1 ->
 Pair.quiet_samples (monitored issue) choices (size xs).+2 [::lo_module_0] (0%num) tail (Some s0) s1.
Proof.
 move=> All Init. elim:tail=>[|i2 rest IH] xs i0 i1 older s0 s1 Split Trace EX Mid;first exact Logic.I.
 move=> s2 WB. split.
 - have [v _]:=successful_edge_view _ _ _ _ _ EX.
   have [w _]:=successful_edge_view _ _ _ _ _ Mid.
   have [u _]:=successful_edge_view _ _ _ _ _ WB.
   unfold monitored,values. rewrite (view_root u) (view_root v).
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
 monitored issue older prev states.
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
 unfold monitored. rewrite (S.root snap). exact (idle _ _ Inactive).
Qed.
Theorem walk choices inputs result :
 generated_lo_run choices inputs = Some result -> 0 < R.input_count inputs ->
 windows choices inputs check ->
 requests issue choices inputs.
Proof.
 move=> Run Pos All id ports statements Found trace init Start.
 have High:=ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run 0 Pos.
 unfold trace in Start |- *. clear trace.
 case Count:(R.input_count inputs)=>[|n];first by rewrite Count in Pos.
 rewrite Count in Start.
 change (R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] (sample_at inputs 0) true = Some init) in Start.
 have Init:ProtocolRun.initial_run choices inputs init.
 { rewrite /ProtocolRun.initial_run /samples Count. exact Start. }
 change ((monitored issue) None None init /\
    Pair.quiet_samples (monitored issue) choices 0 [::lo_module_0] (0%num)
      (sample_at inputs 0 :: map (sample_at inputs) (iota 1 n)) None init).
 have [st [Root Dist]]:=CSRPortResetFacts.CSRPortResetFacts.sample_reset _ _ _ _ _ _ _ Start High.
 have [Idle More]:=Warm.startup choices _ _ Start.
 split;first exact (start_req None None _ _ _ _ _ _ Start Idle Logic.eq_refl).
 move=> first Eval0.
 have [Idle0 Second]:=More _ _ Eval0.
 split;first (exact (start_req None (Some init) _ _ _ _ _ _ Eval0 Idle0 Logic.eq_refl)).
 case:n Count=>[|n] Count;first exact Logic.I.
 move=> second Eval1.
 have Cold:cold (values (Some init)) = true by rewrite /values Root; exact (proj1 Dist).
 split;first (exact (start_req (Some init) (Some first) _ _ _ _ _ _ Eval1 (Second _ _ Eval1) Cold)).
 exact (inner choices inputs init (map (sample_at inputs) (iota 2 n)) All Init
    [::] (sample_at inputs 0) (sample_at inputs 1) init first second
    ltac:(by rewrite /samples Count) Logic.eq_refl Eval0 Eval1).
Qed.
End Group.
Print Assumptions walk.
End CSRPortGroupWalk.
