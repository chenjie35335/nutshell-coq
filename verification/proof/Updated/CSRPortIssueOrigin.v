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
From NutUpdated Require Import CSRPortIssueRegisters CSRPortIssueCapture.
Module CSRPortIssueOrigin.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Module G := CSRPortIssueRegisters.CSRPortIssueRegisters.
Module Lock := CSRPortIssueCapture.CSRPortIssueCapture.
Module A := LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp R.eval_module.
Lemma initial choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc (G.reg G.Inst) (C.current_values st) = zeros 64 /\
 Store.acc (G.reg G.Inst) (C.next_registers st) = zeros 64.
Proof.
 move=> Init.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ G.checked (G.listed G.Inst).
 exact (RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] (0%num)
    [::] [::] sample states _ _ _ _ _ _ _ nutcore_top_lookup (G.declared G.Inst) Q Frame Init).
Qed.
Definition execute choices start xs :=
 R.execute_samples choices 0 [::lo_module_0] (0%num) xs start.
Definition captured choices start xs issue :=
 exists prefix sample suffix before after (v:edge_view choices (F.Cycle (size prefix)) before sample after),
 xs = prefix ++ sample :: suffix /\ execute choices start prefix = Some before /\
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] (0%num) [::] before sample false = Some after /\
 is_zero (Store.acc 8924%num (lane_store v)) = false /\ issue = lane_store v.
Lemma extend choices start xs issue a :
 captured choices start xs issue -> captured choices start (rcons xs a) issue.
Proof.
 move=> [prefix [sample [suffix [before [after [v [E H]]]]]]].
 exists prefix,sample,(rcons suffix a),before,after,v. split; last exact H.
 by rewrite E rcons_cat.
Qed.
Theorem origin choices init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 forall phase prev sample states (u:edge_view choices phase prev sample states),
 execute choices start xs = Some prev ->
 Lock.held G.Inst (lane_store u) <> zeros 64 ->
 exists issue, captured choices start xs issue /\
   forall b, Lock.held b (lane_store u) = Lock.fresh b issue.
Proof.
 move=> Init. elim/last_ind: xs => [|xs x IH] phase prev sample states u Trace Nonzero.
 - have [st [Root [_ Z]]] := initial _ _ _ Init.
   change (Some start = Some prev) in Trace. have Same := Some_inj Trace. subst prev.
   have P := N.all_list_member _ _ _ _ Lock.paths (G.listed G.Inst).
   have Eq := path_value (PCPortRegisters.PCPortRegisters.snap u) _ _ _ _ P.
   have Carry := G.carry u G.Inst st Root.
   exfalso. apply Nonzero. unfold Lock.held,lane_store. unfold lane_store in Carry. by rewrite Eq Carry Z.
 - unfold execute in Trace. rewrite -cats1 R.execute_samples_append add0n in Trace.
   case Pre:(R.execute_samples choices 0 [::lo_module_0] (0%num) xs start) => [before|] in Trace; last discriminate.
   cbn [R.execute_samples] in Trace.
   case Ev:(R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] (0%num) [::] before x false) => [next|] in Trace; last discriminate.
   change (Some next = Some prev) in Trace. have Same := Some_inj Trace. subst next.
   have [v _] := successful_edge_view _ _ _ _ _ Ev.
   have [Hold Fire] := Lock.locked v u.
   case En:(is_zero (Store.acc 8924%num (lane_store v))).
   + have Prior : Lock.held G.Inst (lane_store v) <> zeros 64 by rewrite -(Hold En G.Inst).
     have [source [Found Saved]] := IH _ _ _ _ v Pre Prior.
     exists source. split; first exact (extend _ _ _ _ _ Found).
     move=> b. exact (Logic.eq_trans (Hold En b) (Saved b)).
   + exists (lane_store v). split; last exact (Fire En).
     exists xs,x,[::],before,prev,v. split; first by rewrite cats1.
     exact (conj Pre (conj Ev (conj En Logic.eq_refl))).
Qed.
Print Assumptions origin.
End CSRPortIssueOrigin.
