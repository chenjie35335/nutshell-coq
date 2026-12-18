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
 PCPortRegisters CSRPortCursorBase EventPortCommitRegisters.
From NutFixed Require Import EventPortCommit.
From NutFixed Require Import ForwardNodes CSRPortEntryRegister RFPortJointEntry.
From NutFixed Require Import RFPortJointNoAGates RFPortJointClockPins RFPortJointEntryHistory.
From NutFixed Require Import RFPortJointBusyValid RFPortJointBusyOrigin RFPortJointLaunch
 RFPortJointClockEX RFPortJointClockHold RFPortJointClockLSU RFPortJointClockPending
 CSRPortIssueCapture CSRPortIssueRegisters LSURequestCapture.
Module RFJointBusyStep.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFJointBusyOrigin.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition owner x:=is_zero (Store.acc 8409%num x)=false /\ Store.acc 8367%num x=from_nat 3 1.
Definition regular x :=
 is_zero (Store.acc 8981%num x)=true /\ Store.acc 80464%num x=[::false] /\
 Store.acc 80187%num x=[::false] /\ Store.acc 80186%num x=[::false].
Definition preserved x y :=
 forall b, CSRPortIssueCapture.CSRPortIssueCapture.held b y=CSRPortIssueCapture.CSRPortIssueCapture.held b x.
Section Edges.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Theorem transfer init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start xs older ->
 pending (C.next_registers (view_state v)) ->
 (pending x -> owner x) ->
 Store.acc 80153%num x=zeros 3 -> Store.acc 80211%num x=[::false] ->
 regular x ->
 owner x /\ Store.acc 8924%num x=[::false] /\ owner y /\ preserved x y.
Proof.
 move=> Init Exec Busy Prev Idle SC [Clear [PF [LD ST]]].
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have [Low Reason]:=origin choices init start xs p0 older i0 s0 v Init Exec Busy.
 have Own:owner x.
 { case:Reason=>[Wait|Sent]; first exact (Prev Wait).
   have [Request _]:=LSURequestCapture.LSURequestCapture.source choices init start xs p0 older i0 s0 v Init Exec Sent.
   exact (RFJointLaunch.accepted Snap Idle Request). }
 have [Live Unit]:=Own.
 have Stop:is_zero (Store.acc 8856%num x)=true.
 { case Test:(is_zero _);first reflexivity.
   have Out:=RFJointClockEX.lane Snap Unit Test.
   have Silent:is_zero (Store.acc 80211%num x)=true by rewrite SC.
   have Valid:=RFJointClockLSU.normal Snap Idle Silent PF LD ST Out.
   exfalso. apply Busy.
   exact (RFJointClockPending.consumed choices init start xs p0 older i0 s0 v Init Exec PF LD ST Valid). }
 have Hold:=RFJointClockHold.held Snap Live Stop.
 have Silent:is_zero (Store.acc 8924%num x)=true by rewrite Hold.
 have Next:=RFJointBusyValid.carry_entry v w Live Stop Silent Clear Low.
 have Bus:=proj1 (CSRPortIssueCapture.CSRPortIssueCapture.locked v w) Silent.
 have Same:Store.acc 8367%num y=Store.acc 8367%num x:=Bus CSRPortIssueRegisters.CSRPortIssueRegisters.Unit.
 exact (conj Own (conj Hold (conj (conj Next (Logic.eq_trans Same Unit)) Bus))).
Qed.
End Edges.
Print Assumptions transfer.
End RFJointBusyStep.
