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
From NutFixed Require Import RFPortJointWalkGate RFPortJointWalkCarried RFPortJointWalkOccupied
 RFPortJointWalkAbsent RFPortJointExitFresh RFPortJointClearStep RFPortJointWalkOutput.
From NutFixed Require Import RFPortJointWalkTags RFPortJointWalkFour RFPortJointWalkFlagHistory
 RFPortJointExitRun RFPortJointWalkHistory.
Module RFJointWalkMark.
Import RFJointWalkTags.
Import CheckerWiring CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Section Prefix.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Active:RFJointExitRun.rules choices start inputs.
Theorem history:
 forall xs rest prev i states (w:edge_view choices (F.Cycle (size xs)) prev i states),
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=xs++i::rest -> ProtocolRun.execute choices start xs prev ->
 tagged (lane_store w).
Proof.
 elim/last_ind=>[|xs j IH] rest prev i states w Split Trace Tok Mark.
 - change (Some start=Some prev) in Trace. injection Trace as Eq. subst prev.
   have [old [Root [_ Zero]]]:=RFJointPageAlready.initialized choices _ _ Init.
   rewrite (RFJointPageAlready.current_carry w _ Root) Zero in Mark. discriminate.
 - have Full:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=xs++j::i::rest by rewrite Split -cats1 -catA.
   have [before [Earlier Eval]]:=ProtocolRun.split_last choices start xs j prev Trace.
   have [v _]:=successful_edge_view _ _ _ _ _ Eval.
   have [old [Root Inv]]:=RFJointExitRun.history choices _ start Init inputs Active xs _ before Full Earlier.
   have Cur:=RFJointExitRun.current choices _ _ _ _ v old Root Inv.
   have [old' [Root' Inv']]:=RFJointExitRun.history choices _ start Init inputs Active (rcons xs j) _ prev Split Trace.
   have Next:=RFJointExitRun.current choices _ _ _ _ w old' Root' Inv'.
   have Prior:=IH (i::rest) _ _ _ v Full Earlier.
   have [Old [Silent [PF [Quiet [Owner Wait]]]]]:=RFJointWalkTags.owner choices inputs start Init Along
     xs (i::rest) _ _ _ _ _ _ v w Full Earlier Cur Prior Tok Mark.
   have Busy:=RFJointWalkAbsent.tag _ Next Mark.
   rewrite (LSUResponseRegister.LSUResponseRegister.current_carry w _ (view_root v)) in Busy.
   have Pending:RFJointBusyOrigin.pending (C.next_registers (view_state v)).
   { unfold RFJointBusyOrigin.pending. rewrite Busy. discriminate. }
   have [Warm _]:=RFJointBusyOrigin.origin choices _ start xs _ _ _ _ v Init Earlier Pending.
   split.
   + have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed choices inputs start xs (j::i::rest) before j prev v Init Along Full Earlier.
     have [_ [_ SC]]:=RFJointNoA.actual choices inputs start xs (j::i::rest) before j prev v Init Along Full Earlier.
     have [After _]:=LSUIdleHistory.LSUIdleHistory.observed choices inputs start (rcons xs j) (i::rest) prev i states w Init Along Split Trace.
     exact (RFJointClearStep.keep v w _ _ _ Init Earlier Pending (fun _=>Owner) Idle SC PF After).
   + move=> Miss. have Snap:=PCPortRegisters.PCPortRegisters.snap v.
     have Eq:=RFJointHitUnchanged.held v w Old Tok Quiet Warm (proj2 (proj1 Owner)).
     have Four:=Wait (Logic.eq_trans Eq Miss).
     have Not0:Store.acc 4298%num (lane_store v)<>zeros 3 by rewrite Four;discriminate.
     have Empty:=RFJointWalkFlagHistory.clear choices _ start Init xs _ _ _ _ v Earlier Old Not0.
     have Hold:=RFJointWalkFour.held Snap Four Empty Silent.
     have On:is_zero (Store.acc 3623%num (lane_store v))=true.
     { unfold lane_store in Warm |- *. rewrite (path_value Snap _ _ _ _ RFJointReadReset.p1297) in Warm.
       by rewrite (path_value Snap _ _ _ _ RFJointWalkPhase.p3623). }
     rewrite (RFJointWalkRegister.current_carry w _ (view_root v))
       (RFJointWalkRegister.next_value v (RFJointWalkSelect.t4297 Snap)) On.
     exact Hold.
Qed.
Theorem clean:RFJointWalkHistory.unmarked choices inputs start.
Proof.
 move=> xs rest before i prev v Split Trace Eval [Idle Start].
 have [old [Root Prev]]:=RFJointTokenHistory.history choices _ start Init xs before Trace.
 have [a [b [X [M _]]]]:=RFJointTokenHistory.current choices _ _ _ _ v old Root Prev.
 destruct b;last exact M.
 have [Yes Miss]:=RFJointWalkLaunch.launched (PCPortRegisters.PCPortRegisters.snap v) _ X Start.
 rewrite Yes in X.
 have Four:=proj2 (history xs rest before i prev v Split Trace X M) Miss.
 by rewrite Idle in Four.
Qed.
Theorem waiting xs rest prev phase sample states (w:edge_view choices phase prev sample states):
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=xs++rest -> ProtocolRun.execute choices start xs prev ->
 is_zero (Store.acc 5059%num (lane_store w))=false ->
 Store.acc 80458%num (lane_store w)=[::true;false].
Proof. exact (RFJointWalkHistory.waiting choices inputs start Init Along clean xs rest prev phase sample states w). Qed.
End Prefix.
Print Assumptions history.
Print Assumptions waiting.
End RFJointWalkMark.
