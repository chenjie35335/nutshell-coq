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
From NutFixed Require Import RFPortJointBusyValid RFPortJointClockEX RFPortJointClockHold
 CSRPortIssueCapture CSRPortIssueRegisters RFPortJointFlushLine RFPortJointMulSignals RFPortJointDivSignals RFPortJointMulFun.
Module RFJointDivHold.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFJointMulSignals.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Lemma quiet a:size a = 1 -> ~~lsb a -> is_zero a=true.
Proof. case:a=> [|x [|y tail]];try discriminate. by case:x. Qed.
Lemma high a:size a = 1 -> lsb a -> is_zero a=false.
Proof. case:a=> [|x [|y tail]];try discriminate. by case:x. Qed.
Lemma lower a:size a = 1 -> is_zero a=true -> ~~lsb a.
Proof. case:a=> [|x [|y tail]];try discriminate. by case:x. Qed.
Lemma upper a:size a = 1 -> is_zero a=false -> lsb a.
Proof. case:a=> [|x [|y tail]];try discriminate. by case:x. Qed.
Theorem stable {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1):
 RFJointDivSignals.wants_div (lane_store v)=true -> is_zero (Store.acc 8856%num (lane_store v))=true ->
 is_zero (Store.acc 1297%num (lane_store v))=true ->
 is_zero (Store.acc 8924%num (lane_store v))=true /\ RFJointDivSignals.wants_div (lane_store w)=true.
Proof.
 move=> /andP[/andP[/eqP U /andP[L F0]] D] Stop Low.
 have X:=PCPortRegisters.PCPortRegisters.snap v.
 have Y:=PCPortRegisters.PCPortRegisters.snap w.
 have Live:=high _ (RFJointNoAGates.w8409 X) L.
 have Clear:=quiet _ (RFJointNoAGates.w8351 X) F0.
 rewrite -(proj1 (RFJointFlushLine.both X)) in Clear.
 have Hold:=RFJointClockHold.held X Live Stop.
 have Silent:is_zero (Store.acc 8924%num (lane_store v))=true by rewrite /lane_store Hold.
 have Next:=RFJointBusyValid.carry_entry v w Live Stop Silent Clear Low.
 have Bus:=proj1 (CSRPortIssueCapture.CSRPortIssueCapture.locked v w) Silent.
 have FU:Store.acc 8367%num (lane_store w)=Store.acc 8367%num (lane_store v):=Bus CSRPortIssueRegisters.CSRPortIssueRegisters.Unit.
 have Op:Store.acc 8366%num (lane_store w)=Store.acc 8366%num (lane_store v):=Bus CSRPortIssueRegisters.CSRPortIssueRegisters.Func.
 have Fresh:=RFJointFlushLine.blocked v w Stop.
 unfold lane_store in Fresh. rewrite (proj1 (RFJointFlushLine.both Y)) in Fresh.
 split;first exact Silent. apply/andP. split.
 - apply/andP. split;first by apply/eqP; exact (Logic.eq_trans FU U).
   apply/andP. exact (conj (upper _ (RFJointNoAGates.w8409 Y) Next) (lower _ (RFJointNoAGates.w8351 Y) Fresh)).
 - unfold division,lane_store in D,Op |- *.
   by rewrite (path_value Y _ _ _ _ RFJointMulFun.p76045) Op -(path_value X _ _ _ _ RFJointMulFun.p76045).
Qed.
Print Assumptions stable.
End RFJointDivHold.
