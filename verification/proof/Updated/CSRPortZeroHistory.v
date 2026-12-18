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
From NutUpdated Require Import X0Assertion X0Certificate RegisterEdge CSRRegister.
Module CSRPortZeroHistory.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Definition saved states :=
 exists root, C.state_at [::] states = Some root /\ Store.acc 11599%num (C.next_registers root) = zeros 64.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma preserve choices phase previous sample states :
 saved previous ->
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
 saved states.
Proof.
 move=> [root [At Val]] Eval.
 have [next [E [Z _]]] := X0History.evaluation choices phase previous sample false states
   ltac:(by rewrite At) Eval.
 exists next. exact (conj E Z).
Qed.
Lemma prefix choices init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 forall states, R.execute_samples choices 0 [::lo_module_0] (0%num) xs start = Some states ->
 saved states.
Proof.
 move=> Init. elim/last_ind: xs => [|xs x IH] states Trace.
 - have [next [E [Z _]]] := X0History.evaluation choices F.Initial [::] init true start I Init.
   change (Some start = Some states) in Trace. have Same:=Some_inj Trace. subst states.
   exists next. exact (conj E Z).
 - rewrite -cats1 R.execute_samples_append add0n in Trace.
   case Pre:(R.execute_samples choices 0 [::lo_module_0] (0%num) xs start)=>[before|] in Trace; last discriminate.
   cbn [R.execute_samples] in Trace.
   case Ev:(R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] (0%num) [::] before x false)=>[next|] in Trace; last discriminate.
   change (Some next = Some states) in Trace. have Same:=Some_inj Trace. subst states.
   exact (preserve _ _ _ _ _ (IH _ Pre) Ev).
Qed.
Lemma current {choices phase previous sample states} (v:edge_view choices phase previous sample states) :
 saved previous -> R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
 Store.acc 11599%num (lane_store v) = zeros 64.
Proof.
 move=> [prev [At Val]] Eval.
 have [actual [Root [start [initial [env [Init [Frame _]]]]]]] :=
   RegisterEdge.RegisterEdge.evaluated _ _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have Eq:=Some_inj Root. subst actual.
 have [AtStart _] := CSRRegister.CSRRegister.initialize_zero choices phase [::]
   lo_module_0_stmts (C.state_at [::] previous) _ _ _ start initial _ _ _ _ _ _
   X0Certificate.X0Certificate.bound ltac:(by rewrite At) Init.
 exact (Logic.eq_trans (Frame _ X0Certificate.X0Certificate.preserved) AtStart).
Qed.
Print Assumptions prefix.
Print Assumptions current.
End CSRPortZeroHistory.
