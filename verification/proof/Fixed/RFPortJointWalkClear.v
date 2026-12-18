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
From NutFixed Require Import RFPortJointWalkMark RFPortJointWalkSnapshot RFPortJointWalkPaths
 RFPortJointTokenOutput RFPortJointTokenExitFacts RFPortJointTokenMiss.
Module RFJointWalkClear.
Import RFJointWalkTags.
Import CheckerWiring CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Section Prefix.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Active:RFJointExitRun.rules choices start inputs.
Definition registers:=
 forall xs rest before j prev (v:edge_view choices (F.Cycle (size xs)) before j prev)
 phase i states (w:edge_view choices phase prev i states),
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=xs++j::rest -> ProtocolRun.execute choices start xs before ->
 is_zero (Store.acc 1297%num (lane_store v))=true -> Store.acc 8367%num (lane_store v)=from_nat 3 1 ->
 Store.acc 80464%num (lane_store v)=[::false] ->
 Store.acc 80187%num (lane_store v)=[::false] -> Store.acc 80186%num (lane_store v)=[::false] ->
 Store.acc 76599%num (lane_store w)=C.fit (Fuint 64) (Store.acc 76599%num (lane_store v)) /\
 Store.acc 76658%num (lane_store w)=C.fit (Fuint 2) (Store.acc 76658%num (lane_store v)).
Hypothesis Reg:registers.
Lemma outside xs rest prev i states (w:edge_view choices (F.Cycle (size xs)) prev i states):
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=xs++i::rest -> ProtocolRun.execute choices start xs prev ->
 Store.acc 4936%num (lane_store w)=[::true] ->
 is_zero (Store.acc 5059%num (lane_store w))=true.
Proof.
 move=> Split Trace Hit. case Wait:(is_zero (Store.acc 5059%num (lane_store w)));first reflexivity.
 have Width:=RFJointWalkWait.width choices _ start xs _ _ _ _ w Init Trace.
 have Two:=RFJointWalkSelect.detects5059 (PCPortRegisters.PCPortRegisters.snap w) Width Wait.
 have [_ [_ Miss]]:=RFJointWalkHistory.history choices inputs start Init Along
   (RFJointWalkMark.clean choices inputs start Init Along Active) xs _ _ _ _ _ w Split Trace (or_intror Two).
 by rewrite Hit in Miss.
Qed.
Definition low s:=Store.acc 4301%num s=[::false] /\ Store.acc 4299%num s=[::false].
Theorem marked :
 forall xs rest prev i states (w:edge_view choices (F.Cycle (size xs)) prev i states),
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=xs++i::rest -> ProtocolRun.execute choices start xs prev ->
 Store.acc 3566%num (lane_store w)=[::true] -> Store.acc 3542%num (lane_store w)=[::true] ->
 low (lane_store w).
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
   have Prior:=RFJointWalkMark.history choices inputs start Init Along Active xs (i::rest) _ _ _ v Full Earlier.
   have [Old [Silent [PF [Quiet [Owner Wait]]]]]:=RFJointWalkTags.owner choices inputs start Init Along
     xs (i::rest) _ _ _ _ _ _ v w Full Earlier Cur Prior Tok Mark.
   have Busy:=RFJointWalkAbsent.tag _ Next Mark.
   rewrite (LSUResponseRegister.LSUResponseRegister.current_carry w _ (view_root v)) in Busy.
   have Pending:RFJointBusyOrigin.pending (C.next_registers (view_state v)).
   { unfold RFJointBusyOrigin.pending. rewrite Busy. discriminate. }
   have [Warm _]:=RFJointBusyOrigin.origin choices _ start xs _ _ _ _ v Init Earlier Pending.
   have Unit:=proj2 (proj1 Owner).
   have [PX _]:=RFJointNoA.actual choices inputs start xs (j::i::rest) before j prev v Init Along Full Earlier.
   have [PY _]:=RFJointNoA.actual choices inputs start (rcons xs j) (i::rest) prev i states w Init Along Split Trace.
   have [_ [_ [LD ST]]]:=RFJointClearStep.normal v Owner PF.
   have [Status Mode]:=Reg xs (i::rest) before j prev v _ _ _ w Full Earlier Warm Unit PF LD ST.
   have Snap:=PCPortRegisters.PCPortRegisters.snap v.
   have EndSnap:=PCPortRegisters.PCPortRegisters.snap w.
   have [_ [h H]]:=RFJointTokenExitFacts.b4936 EndSnap.
   destruct h;last first.
   { have Four:=proj2 (RFJointWalkMark.history choices inputs start Init Along Active (rcons xs j) rest _ _ _ w Split Trace Tok Mark) H.
     case E:(is_zero (Store.acc 5059%num (lane_store w))).
     - exact (RFJointTokenMiss.miss EndSnap H E).
     - have Width:=RFJointWalkWait.width choices _ start (rcons xs j) _ _ _ _ w Init Trace.
       have Two:=RFJointWalkSelect.detects5059 EndSnap Width E. by rewrite Four in Two. }
   have Same:=RFJointHitUnchanged.held v w Old Tok Quiet Warm Unit.
   have Hit:=Logic.eq_trans Same H.
   have [DL DS]:=RFJointWalkSnapshot.held v w Old Tok Quiet Warm Unit PX PY Status Mode Hit.
   have [L0 S0]:=RFJointWalkPaths.clean Snap (outside xs (i::rest) _ _ _ v Full Earlier Hit).
   have [L1 S1]:=RFJointWalkPaths.clean EndSnap (outside (rcons xs j) rest _ _ _ w Split Trace H).
   have [A B]:low (lane_store v).
   { have [prior [Root0 Inv0]]:=RFJointTokenHistory.history choices _ start Init xs before Earlier.
     have [a [b [_ [M _]]]]:=RFJointTokenHistory.current choices _ _ _ _ v prior Root0 Inv0.
     have [_ [Yes|Out]]:=RFJointWalkCarried.marked v w b M Mark.
     - exact (IH (i::rest) _ _ _ v Full Earlier Old Yes).
     - exact (RFJointTokenOutput.clean Snap Out). }
   split.
   + exact (Logic.eq_trans L1 (Logic.eq_trans (Logic.eq_sym DL) (Logic.eq_trans (Logic.eq_sym L0) A))).
   + exact (Logic.eq_trans S1 (Logic.eq_trans (Logic.eq_sym DS) (Logic.eq_trans (Logic.eq_sym S0) B))).
Qed.
End Prefix.
Print Assumptions marked.
End RFJointWalkClear.
