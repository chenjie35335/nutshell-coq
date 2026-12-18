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
From NutFixed Require Import RFPortJointExitState RFPortJointExitRegister RFPortJointExitExact
 FakeCacheStateRegister XbarSourceRegister LSUWaitStable LSUResponseSilent LSUResponseTransition LSUResponsePredecessor LSUResponseStateCone.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import RFPortJointWalkOrigin RFPortJointWalkOwner RFPortJointBusyOrigin LSUIdleHistory RFPortJointNoA
 RFPortJointHitOrigin RFPortJointHitStable RFPortJointTokenPriorFault RFPortJointWalkWait RFPortJointTokenHistory.
From NutFixed Require Import RFPortJointWalkRejected RFPortJointWalkSelect RFPortJointWalkBranch
 RFPortJointWalkRegister RFPortJointReadReset RFPortJointFaultRisk.
From NutFixed Require Import RFPortJointWalkPhase RFPortJointWalkKeep RFPortJointWalkActive
 RFPortJointWalkLaunch RFPortJointHitUnchanged RFPortJointTokenEquation LSURequestCapture LSURequestQuiet.
From NutFixed Require Import RFPortJointWalkLedger.
Module RFJointWalkHistory.
Module P:=LoRunPrefixSamples.LoRunPrefixSamples.
Import CheckerWiring CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Import RFJointWalkLedger.
Section Prefix.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
Definition unmarked := forall xs rest before i prev (v:edge_view choices (F.Cycle (size xs)) before i prev),
 P.samples inputs=xs++i::rest -> ProtocolRun.execute choices start xs before ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] before i false=Some prev ->
 launch (lane_store v) -> Store.acc 3542%num (lane_store v)=[::false].
Theorem history :
 unmarked ->
 forall xs rest prev phase sample states (w:edge_view choices phase prev sample states),
 P.samples inputs=xs++rest -> ProtocolRun.execute choices start xs prev ->
 pending (lane_store w) -> owns (lane_store w).
Proof.
 move=> Entry. elim/last_ind=>[|xs i IH] rest prev phase sample states w Split Trace Busy.
 - change (Some start=Some prev) in Trace. injection Trace as Eq. subst prev.
   have [old [Root [_ Init0]]]:=RFJointWalkRegister.initialized choices _ _ Init.
   unfold pending,RFJointWalkActive.in_walk in Busy.
   rewrite (RFJointWalkRegister.current_carry w old Root) Init0 in Busy.
   by case:Busy;discriminate.
 - have Full:P.samples inputs=xs++i::rest by rewrite Split -cats1 -catA.
   have [before [Earlier Eval]]:=ProtocolRun.split_last choices start xs i prev Trace.
   have [v _]:=successful_edge_view _ _ _ _ _ Eval.
   have Snap:=PCPortRegisters.PCPortRegisters.snap v.
   unfold pending in Busy.
   rewrite (RFJointWalkRegister.current_carry w _ (view_root v))
     (RFJointWalkRegister.next_value v (RFJointWalkSelect.t4297 Snap)) in Busy.
   case On:(is_zero (Store.acc 3623%num (lane_store v))) in Busy;last by case:Busy;discriminate.
   have Width:=RFJointWalkWait.width choices _ start xs _ _ _ _ v Init Earlier.
   have [First|[Running _]]:=RFJointWalkActive.previous Snap Width Busy.
   + have [old [Root Prev]]:=RFJointTokenHistory.history choices _ start Init xs before Earlier.
     have [a [b [X _]]]:=RFJointTokenHistory.current choices _ _ _ _ v old Root Prev.
     have Mark:=Entry xs rest before i prev v Full Earlier Eval First.
     have [Yes Miss]:=RFJointWalkLaunch.launched Snap _ X (proj2 First).
     rewrite Yes in X.
     exact (preserve choices inputs start Init Along xs rest _ _ _ _ _ _ v w Full Earlier On
        (or_introl First) (conj X (conj Mark Miss))).
   + exact (preserve choices inputs start Init Along xs rest _ _ _ _ _ _ v w Full Earlier On
        (or_intror Running) (IH (i::rest) _ _ _ _ v Full Earlier Running)).
Qed.
Theorem waiting :
 unmarked ->
 forall xs rest prev phase sample states (w:edge_view choices phase prev sample states),
 P.samples inputs=xs++rest -> ProtocolRun.execute choices start xs prev ->
 is_zero (Store.acc 5059%num (lane_store w))=false ->
 Store.acc 80458%num (lane_store w)=[::true;false].
Proof.
 move=> Entry xs rest prev phase sample states w Split Trace Wait.
 have Width:=RFJointWalkWait.width choices _ start xs _ _ _ _ w Init Trace.
 have Two:=RFJointWalkSelect.detects5059 (PCPortRegisters.PCPortRegisters.snap w) Width Wait.
 have [T [M _]]:=history Entry xs rest prev phase sample states w Split Trace (or_intror Two).
 exact (RFJointTokenHistory.translating choices _ start Init xs _ _ _ _ w Trace T M).
Qed.
End Prefix.
Print Assumptions waiting.
End RFJointWalkHistory.
