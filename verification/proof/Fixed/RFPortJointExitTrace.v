From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 LSUResponseRegister RFPortJointPageAlready RFPortJointPageToken
 RFPortJointTokenLaw RFPortJointTokenStep.
From NutFixed Require Import RFPortJointExitState RFPortJointExitRegister RFPortJointExitTight
 FakeCacheStateRegister XbarSourceRegister LSUWaitStable LSUResponseSilent LSUResponseTransition LSUResponsePredecessor LSUResponseStateCone.
From NutProof Require Import LoRunPrefixSamples.
Module RFJointExitTrace.
Module P:=LoRunPrefixSamples.LoRunPrefixSamples.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFJointExitState.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Theorem current choices phase previous sample states
 (view:edge_view choices phase previous sample states) old :
 C.state_at [::] previous=Some old -> coherent (C.next_registers old) -> coherent (lane_store view).
Proof.
 move=> Root. unfold coherent,cache.
 by rewrite (LSUResponseRegister.LSUResponseRegister.current_carry view old Root)
            (FakeCacheStateRegister.FakeCacheStateRegister.current_carry view old Root)
            (XbarSourceRegister.XbarSourceRegister.current_carry view old Root)
            (RFJointExitRegister.current_carry view old Root)
            (RFJointPageAlready.current_carry view old Root).
Qed.
Section Prefix.
Variables (choices:F.invalid_choices) (init:C.sample) (start:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start.
Variable inputs:seq (VarOrder.T*seq bits).
Definition rules:=
 forall xs rest previous sample states (v:edge_view choices (F.Cycle (size xs)) previous sample states),
 P.samples inputs=xs++sample::rest -> ProtocolRun.execute choices start xs previous ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] previous sample false=Some states ->
 from_cpu (lane_store v) /\ retained (lane_store v) (C.next_registers (view_state v)) /\
 RFJointExitTight.guard (lane_store v).
Hypothesis Active:rules.
Theorem history xs rest prev :
 P.samples inputs=xs++rest ->
 ProtocolRun.execute choices start xs prev ->
 exists old,C.state_at [::] prev=Some old /\ coherent (C.next_registers old).
Proof.
 elim/last_ind:xs rest prev=>[|xs i IH] rest prev Split Trace.
 - change (Some start=Some prev) in Trace. injection Trace as Eq. subst prev.
   have [one [R1 [_ T]]]:=RFJointExitRegister.initialized choices init start Init.
   have [two [R2 [_ M]]]:=RFJointPageAlready.initialized choices init start Init.
   have [three [R3 [_ Empty]]]:=FakeCacheStateRegister.FakeCacheStateRegister.initialized choices init start Init.
   rewrite R1 in R2 R3. injection R2 as Same. subst two. injection R3 as More. subst three.
   exists one. split;first exact R1. exists false,false. split;first exact T. split;first exact M.
   split;last by split;discriminate.
   move=> [Bad _]. by rewrite Empty in Bad.
 - have [before [Earlier Eval]]:=ProtocolRun.split_last choices start xs i prev Trace.
   have [v _]:=successful_edge_view _ _ _ _ _ Eval.
   have Cut:P.samples inputs=xs++i::rest by rewrite Split -cats1 -catA.
   have [old [Root Prev]]:=IH _ _ Cut Earlier.
   have [Resp [Carry Clean]]:=Active xs rest before i prev v Cut Earlier Eval.
   exists (view_state v). split;first exact (view_root v).
   exact (RFJointExitTight.advance choices init start xs _ _ _ _ v Init Earlier Resp Carry Clean
       (current choices _ _ _ _ v old Root Prev)).
Qed.
Theorem response xs rest previous sample states (v:edge_view choices (F.Cycle (size xs)) previous sample states):
 P.samples inputs=xs++sample::rest -> ProtocolRun.execute choices start xs previous ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] previous sample false=Some states ->
 is_zero (Store.acc 1808%num (lane_store v))=false ->
 Store.acc 80458%num (lane_store v)=[::false;true].
Proof.
 move=> Split Exec Eval Live. have [old [Root Prev]]:=history xs _ previous Split Exec.
 have [a0 [b0 [_ [_ [Owner _]]]]]:=current choices _ _ _ _ v old Root Prev.
 have [Resp _]:=Active xs rest previous sample states v Split Exec Eval.
 apply (fun H=>proj2 (proj2 (Owner (Resp H)))).
 split;first exact (LSUWaitStable.LSUWaitStable.ready_value v).
 have [finish [enable [valid [reqready [ready [reqvalid [pf [partial [a [b [Front Step]]]]]]]]]]] :=
 LSUResponseTransition.LSUResponseTransition.actual choices init start xs _ previous sample states v Init Exec.
 have Input := LSUResponsePredecessor.LSUResponsePredecessor.frontier_value
 _ _ _ 80161%num (Fuint 1) [::valid] Front
 ltac:(unfold LSUResponseStateCone.LSUResponseStateCone.frontier; do 2 right; left; reflexivity).
 destruct valid;first exact Input.
 have Bad:=LSUResponseSilent.LSUResponseSilent.response v Input. by rewrite Live in Bad.
Qed.
End Prefix.
Print Assumptions history.
Print Assumptions response.
End RFJointExitTrace.
