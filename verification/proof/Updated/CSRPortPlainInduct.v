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
From NutUpdated Require Import CSRPortRequestsPlain CSRPortPairs CSRPortResetLift CSRPortResetRun
 CSRPortLocal CSRPortRelaxed CSRPortSilentHistory CSRPortAddr CSRPortAddrEdges CSRPortConfig CSRPortConfigEdges.
Module CSRPortPlainInduct.
Import ActualFlatEdgeView CheckerRows.CheckerRows CSRPortResetRun.CSRPortResetRun
 CSRPortResetLift.CSRPortResetLift.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp R.eval_module.
Definition live q states :=
 CSRPortSilentHistory.CSRPortSilentHistory.invariant F.Initial q states /\
 CSRPortAddrSilentHistory.invariant F.Initial q states /\
 CSRPortConfigSilentHistory.invariant F.Initial q states.
Definition valid older :=
 CSRPortRelaxed.CSRPortRelaxed.valid (values older) /\
 CSRPortAddrRelaxed.valid (values older) /\ CSRPortConfigRelaxed.valid (values older).
Definition requests3 a b c :=
 monitored RequestsRelaxed.issue a b c /\
 monitored RequestsAddr.issue a b c /\ monitored RequestsConfig.issue a b c.
Definition conditional a b c :=
 match b with None => requests3 a b c | Some prev => live a prev -> requests3 a b c end.
Lemma next_live choices phase prev sample (flag:bool) states older :
 (if flag then older = None else live older prev) ->
 valid older ->
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] prev sample flag = Some states ->
 gate older (if flag then None else Some prev) states ->
 requests3 older (if flag then None else Some prev) states ->
 valid (Some states) /\ live (if flag then None else Some prev) states.
Proof.
 move=> Prior [A [B D]] Eval Gate [Req1 [Req2 Req3]].
 have H1:=CSRPortLocal.CSRPortLocal.evaluation _ _ _ _ _ _ Eval.
 have H2:=CSRPortAddrLocal.evaluation _ _ _ _ _ _ Eval.
 have H3:=CSRPortConfigLocal.evaluation _ _ _ _ _ _ Eval.
 have G1:=CSRPortRelaxed.CSRPortRelaxed.bridge _ _ _ A H1 (RequestsRelaxed.restore_gate _ _ _ Gate Req1).
 have G2:=CSRPortAddrRelaxed.bridge _ _ _ B H2 (RequestsAddr.restore_gate _ _ _ Gate Req2).
 have G3:=CSRPortConfigRelaxed.bridge _ _ _ D H3 (RequestsConfig.restore_gate _ _ _ Gate Req3).
 split.
 - exact (conj (CSRPortRelaxed.CSRPortRelaxed.good_values _ H1)
    (conj (CSRPortAddrRelaxed.good_values _ H2) (CSRPortConfigRelaxed.good_values _ H3))).
 have P1:(if flag then older = None else CSRPortSilentHistory.CSRPortSilentHistory.invariant phase older prev).
 { destruct flag;first exact Prior. exact (proj1 Prior). }
 have P2:(if flag then older = None else CSRPortAddrSilentHistory.invariant phase older prev).
 { destruct flag;first exact Prior. exact (proj1 (proj2 Prior)). }
 have P3:(if flag then older = None else CSRPortConfigSilentHistory.invariant phase older prev).
 { destruct flag;first exact Prior. exact (proj2 (proj2 Prior)). }
 exact (conj (CSRPortSilentHistory.CSRPortSilentHistory.evaluation _ _ _ _ _ _ _ P1 Eval G1)
    (conj (CSRPortAddrSilentHistory.evaluation _ _ _ _ _ _ _ P2 Eval G2)
      (CSRPortConfigSilentHistory.evaluation _ _ _ _ _ _ _ P3 Eval G3))).
Qed.
Lemma traverse choices xs : forall k older prev,
 valid older -> valid (Some prev) -> live older prev ->
 Pair.quiet_samples gate choices k [::lo_module_0] (0%num) xs older prev ->
 Pair.quiet_samples conditional choices k [::lo_module_0] (0%num) xs older prev ->
 Pair.quiet_samples requests3 choices k [::lo_module_0] (0%num) xs older prev.
Proof.
 elim:xs=>[|x tail IH] k older prev Old Good Prior Gates Source; first exact Logic.I.
 move=> next Eval.
 have [Gate Rest]:=Gates next Eval. have [Build More]:=Source next Eval.
 have Req:=Build Prior.
 have [Valid Live]:=next_live choices (F.Cycle k) prev x false next older Prior Old Eval Gate Req.
 exact (conj Req (IH _ _ _ Good Valid Live Rest More)).
Qed.
Theorem inductive_requests choices inputs result :
 generated_lo_run choices inputs = Some result -> 0 < R.input_count inputs ->
 Pair.protocol conditional choices (0%num) [::lo_module_0] inputs ->
 Pair.protocol requests3 choices (0%num) [::lo_module_0] inputs.
Proof.
 move=> Run Pos Source id ports stmts Found trace init Eval.
 have [Gate Rest]:=positive_protocol _ _ _ Run Pos _ _ _ Found init Eval.
 have [Req More]:=Source _ _ _ Found init Eval.
 have Old:valid None:=conj Logic.I (conj Logic.I Logic.I).
 have [Valid Live]:=next_live choices F.Initial [::] _ true init None Logic.eq_refl Old Eval Gate Req.
 exact (conj Req (traverse choices trace 0 None init Old Valid Live Rest More)).
Qed.
Print Assumptions inductive_requests.
End CSRPortPlainInduct.
