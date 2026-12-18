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
From NutUpdated Require Import CSRPortMisaStep CSRPortIRQPorts.
From NutUpdated Require RFPortCSRXLen.
Module CSRPortMisaHistory.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortMisaStep.CSRPortMisaStep CSRPortIRQPorts.CSRPortIRQPorts.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma keep choices phase prev sample states :
 saved misa_reset prev ->
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] prev sample false = Some states ->
 saved misa_reset states /\
 (forall st, C.state_at [::] states = Some st -> Store.acc 20533%num (C.current_values st) = misa_reset).
Proof.
 move=> H E. exact (step _ _ _ _ _ _ H Logic.eq_refl (or_introl Logic.eq_refl) E).
Qed.
Lemma remainder choices rest :
 forall index start, saved misa_reset start ->
 forall states, R.execute_samples choices index [::lo_module_0] (0%num) rest start = Some states ->
 saved misa_reset states.
Proof.
 elim: rest=> [|x xs IH] index start Saved states Trace.
 - change (Some start = Some states) in Trace. have Same:=Some_inj Trace. subst states. exact Saved.
 - cbn [R.execute_samples] in Trace.
   case Ev:(R.eval_module choices (F.Cycle index) 1 [::lo_module_0] (0%num) [::] start x false)=>[next|] in Trace; last discriminate.
   exact (IH index.+1 next (proj1 (keep _ _ _ _ _ Saved Ev)) states Trace).
Qed.
Lemma prefix choices init start first rest states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 C.lookup 2%num first = Some [::true] ->
 R.execute_samples choices 0 [::lo_module_0] (0%num) (first::rest) start = Some states ->
 saved misa_reset states.
Proof.
 move=> Init High Trace. cbn [R.execute_samples] in Trace.
 case Ev:(R.eval_module choices (F.Cycle 0) 1 [::lo_module_0] (0%num) [::] start first false)=>[next|] in Trace; last discriminate.
 have [Saved _]:=step _ _ _ _ _ _ (initial _ _ _ Init) Logic.eq_refl (or_intror High) Ev.
 exact (remainder choices rest 1 next Saved states Trace).
Qed.
Theorem mode {choices phase previous sample states} (v:edge_view choices phase previous sample states)
 inputs result init start rest :
 generated_lo_run choices inputs = Some result ->
 0 < R.input_count inputs ->
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 R.execute_samples choices 0 [::lo_module_0] (0%num)
    (ResetExecution.ResetExecution.P.cycle_sample inputs 0::rest) start = Some previous ->
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
 RFPortCSRXLen.CSRXLen.rv64 (lane_store v).
Proof.
 move=> Run Pos Init Trace Eval.
 have High:=ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run 0 Pos.
 have Saved:=prefix _ _ _ _ _ _ Init High Trace.
 have Data:Store.acc 20533%num (lane_store v) = misa_reset := proj2 (keep _ _ _ _ _ Saved Eval) _ (view_root v).
 by rewrite /RFPortCSRXLen.CSRXLen.rv64 Data.
Qed.
Print Assumptions mode.
End CSRPortMisaHistory.
