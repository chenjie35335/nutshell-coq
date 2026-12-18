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
Module RFJointWalkLedger.
Import CheckerWiring CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition owns s:= Store.acc 3566%num s=[::true] /\ Store.acc 3542%num s=[::false] /\
 Store.acc 4936%num s=[::false].
Definition pending s:=RFJointWalkActive.in_walk (Store.acc 4298%num s).
Definition launch s:=Store.acc 4298%num s=zeros 3 /\ is_zero (Store.acc 5204%num s)=false.
Lemma phase_ok s:launch s \/ pending s ->
 Store.acc 4298%num s<>from_nat 3 4 /\ Store.acc 4298%num s<>from_nat 3 5.
Proof. by case=>[[H _]|[H|H]];rewrite H;split;discriminate. Qed.
Section Prefix.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
Theorem preserve xs rest before i prev phase sample states
 (v:edge_view choices (F.Cycle (size xs)) before i prev)
 (w:edge_view choices phase prev sample states):
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=xs++i::rest -> ProtocolRun.execute choices start xs before ->
 is_zero (Store.acc 3623%num (lane_store v))=true ->
 launch (lane_store v) \/ pending (lane_store v) ->
 owns (lane_store v) -> owns (lane_store w).
Proof.
 move=> Full Earlier On Action [Tok [Mark Miss]].
 have [No4 No5]:=phase_ok _ Action.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have Warm:is_zero (Store.acc 1297%num (lane_store v))=true.
 { unfold lane_store in On |- *. rewrite (path_value Snap _ _ _ _ RFJointWalkPhase.p3623) in On.
   by rewrite (path_value Snap _ _ _ _ RFJointReadReset.p1297). }
 have Low:is_zero (Store.acc 80175%num (lane_store v))=true.
 { unfold lane_store in On |- *. rewrite (path_value Snap _ _ _ _ RFJointWalkPhase.p3623) in On.
   by rewrite (path_value Snap _ _ _ _ RFJointTokenEquation.p80175). }
 have One:=RFJointTokenHistory.translating choices _ start Init xs _ _ _ _ v Earlier Tok Mark.
 have PF:=RFJointWalkPhase.guard choices inputs start Init Along xs (i::rest) _ _ _ _ v Full Earlier Tok One Miss No5.
 have [New Free]:=RFJointWalkKeep.keep choices _ start xs _ _ _ _ _ _ _ v w Init Earlier Low Tok Mark Miss PF No4.
 have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed choices inputs start xs (i::rest) before i prev v Init Along Full Earlier.
 have [[_ Unit] _]:=RFJointWalkOwner.seen choices inputs start Init Along xs (i::rest) _ _ _ _ v Full Earlier Idle One.
 have Busy:is_zero (Store.acc 80458%num (lane_store v))=false by rewrite One.
 have Quiet:Store.acc 80196%num (lane_store v)=[::false].
 { have Q:=LSURequestQuiet.LSURequestQuiet.inner choices _ start xs _ _ _ _ v Init Earlier Busy.
   unfold lane_store in Q |- *. by rewrite (path_value Snap _ _ _ _ LSURequestCapture.LSURequestCapture.request_path) Q. }
 have Eq:=RFJointHitUnchanged.held v w Tok New Quiet Warm Unit.
 exact (conj New (conj Free (Logic.eq_trans (Logic.eq_sym Eq) Miss))).
Qed.
End Prefix.
Print Assumptions preserve.
End RFJointWalkLedger.
