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
Module RFJointWalkPhase.
Module P:=LoRunPrefixSamples.LoRunPrefixSamples.
Import CheckerWiring CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Lemma p3623:chain S.table S.base regs 1 3623%num 2%num [::99317;102825].
Proof. vm_compute;reflexivity. Qed.
Section Prefix.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
Theorem guard xs rest prev phase sample states (w:edge_view choices phase prev sample states):
 P.samples inputs=xs++rest -> ProtocolRun.execute choices start xs prev ->
 Store.acc 3566%num (lane_store w)=[::true] ->
 Store.acc 80458%num (lane_store w)=[::true;false] ->
 Store.acc 4936%num (lane_store w)=[::false] ->
 Store.acc 4298%num (lane_store w)<>from_nat 3 5 ->
 Store.acc 80464%num (lane_store w)=[::false].
Proof.
 case/lastP:xs=>[|xs i] Split Exec.
 - change (Some start=Some prev) in Exec. injection Exec as Eq. subst prev.
   move=> _ _ _ _. exact (RFJointTokenPriorFault.initial choices _ _ _ _ _ w Init).
 - move=> Tok State Miss Wait.
   have Full:P.samples inputs=xs++i::rest by rewrite Split -cats1 -catA.
   have [before [Earlier Eval]]:=ProtocolRun.split_last choices start xs i prev Exec.
   have [v _]:=successful_edge_view _ _ _ _ _ Eval.
   rewrite (LSUResponseRegister.LSUResponseRegister.current_carry w _ (view_root v)) in State.
   have Cases:=RFJointHitOrigin.source choices _ start xs _ _ _ _ _ _ _ v w Init Earlier State.
   case:Cases=>[Done|[Busy Quiet]]; first exact Done.
   have Pending:RFJointBusyOrigin.pending (C.next_registers (view_state v)).
   { unfold RFJointBusyOrigin.pending. rewrite State. discriminate. }
   have [Warm _]:=RFJointBusyOrigin.origin choices _ start xs _ _ _ _ v Init Earlier Pending.
   have [_ Back]:=RFJointWalkOrigin.predecessor choices _ start xs _ _ _ _ v Init Earlier State.
   have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed choices inputs start xs (i::rest) before i prev v Init Along Full Earlier.
   have [[_ Unit] _]:=RFJointWalkOwner.seen choices inputs start Init Along xs (i::rest) _ _ _ _ v Full Earlier Idle (Back Busy).
   have [old [Root Prev]]:=RFJointTokenHistory.history choices _ start Init xs before Earlier.
   have [a [b [X _]]]:=RFJointTokenHistory.current choices _ _ _ _ v old Root Prev.
   have Old:=RFJointHitStable.old_miss v w a X Tok Miss Quiet Warm Unit.
   have Snap:=PCPortRegisters.PCPortRegisters.snap v.
   have [Safe|[Hit|[Resp Failed]]]:=RFJointFaultRisk.source v w;first exact Safe.
   + by rewrite Old in Hit.
   + have Width:=RFJointWalkWait.width choices _ start xs _ _ _ _ v Init Earlier.
     have Two:=RFJointWalkSelect.detects5059 Snap Width Resp.
     have Bad:=RFJointWalkRejected.rejected Snap Two Failed.
     have On:is_zero (Store.acc 3623%num (lane_store v))=true.
     { unfold lane_store in Warm |- *.
       rewrite (path_value Snap _ _ _ _ RFJointReadReset.p1297) in Warm.
       by rewrite (path_value Snap _ _ _ _ p3623). }
     exfalso. apply Wait.
     rewrite (RFJointWalkRegister.current_carry w _ (view_root v))
       (RFJointWalkRegister.next_value v (RFJointWalkSelect.t4297 Snap)) On.
     exact Bad.
Qed.
End Prefix.
Print Assumptions guard.
End RFJointWalkPhase.
