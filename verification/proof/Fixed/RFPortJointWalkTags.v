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
Module RFJointWalkTags.
Import CheckerWiring CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition tagged s:=Store.acc 3566%num s=[::true] -> Store.acc 3542%num s=[::true] ->
 RFJointClearStep.resident s /\ (Store.acc 4936%num s=[::false] -> Store.acc 4298%num s=from_nat 3 4).
Section Prefix.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
Theorem owner xs rest before i prev phase sample states
 (v:edge_view choices (F.Cycle (size xs)) before i prev)
 (w:edge_view choices phase prev sample states):
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=xs++i::rest -> ProtocolRun.execute choices start xs before ->
 RFJointExitState.coherent (lane_store v) ->
 tagged (lane_store v) ->
 Store.acc 3566%num (lane_store w)=[::true] -> Store.acc 3542%num (lane_store w)=[::true] ->
 Store.acc 3566%num (lane_store v)=[::true] /\ Store.acc 5222%num (lane_store v)=[::false] /\
 Store.acc 80464%num (lane_store v)=[::false] /\ Store.acc 80196%num (lane_store v)=[::false] /\
 RFJointClearStep.resident (lane_store v) /\
 (Store.acc 4936%num (lane_store v)=[::false] -> Store.acc 4298%num (lane_store v)=from_nat 3 4).
Proof.
 move=> Full Earlier Track Prior Tok Mark.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have [old [Root Prev]]:=RFJointTokenHistory.history choices _ start Init xs before Earlier.
 have [a [b [X [B L]]]]:=RFJointTokenHistory.current choices _ _ _ _ v old Root Prev.
 have [Silent Side]:=RFJointWalkCarried.marked v w b B Mark.
 have From:Store.acc 3542%num (lane_store v)=[::true] \/
   (Store.acc 80458%num (lane_store v)=[::true;false] /\ Store.acc 3700%num (lane_store v)=[::true]).
 { destruct b;first exact (or_introl B).
   case:Side=>[M|Out];first by rewrite B in M.
   have [On _]:=RFJointExitFresh.active Snap Out.
   unfold lane_store in X. rewrite X in On. destruct a;last discriminate.
   exact (or_intror (conj (L Logic.eq_refl Logic.eq_refl) Out)). }
 have Busy:is_zero (Store.acc 80458%num (lane_store v))=false.
 { case:From=>[M|[One _]];first by rewrite (RFJointWalkAbsent.tag _ Track M).
   by rewrite One. }
 have Quiet:Store.acc 80196%num (lane_store v)=[::false].
 { have Q:=LSURequestQuiet.LSURequestQuiet.inner choices _ start xs _ _ _ _ v Init Earlier Busy.
   unfold lane_store in Q |- *. by rewrite (path_value Snap _ _ _ _ LSURequestCapture.LSURequestCapture.request_path) Q. }
 have Empty:=RFJointWalkAbsent.empty Snap Quiet.
 have [Old PF]:=RFJointWalkOccupied.clean v w a b X B Empty Tok.
 split;first exact Old. split;first exact Silent. split;first exact PF. split;first exact Quiet.
 case:From=>[M|[One Out]];first exact (Prior Old M).
 have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed choices inputs start xs (i::rest) before i prev v Init Along Full Earlier.
 split;first exact (RFJointWalkOwner.seen choices inputs start Init Along xs (i::rest) _ _ _ _ v Full Earlier Idle One).
 move=> Miss. exact (RFJointWalkSelect.detects4953 Snap
   (RFJointWalkWait.width choices _ start xs _ _ _ _ v Init Earlier) (RFJointWalkOutput.wait Snap Out Miss)).
Qed.
End Prefix.
Print Assumptions owner.
End RFJointWalkTags.
