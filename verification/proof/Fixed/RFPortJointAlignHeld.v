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
From NutFixed Require Import RFPortJointAlignFunc RFPortJointAlignAddress RFPortJointAlignGate
 RFPortLoadHistoryIssue CSRPortIssueRegisters CSRPortIssueCapture.
Module RFJointAlignHeld.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Theorem stable {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1):
 Store.acc 80153%num (lane_store v)=zeros 3 ->
 Store.acc 80153%num (lane_store w)=zeros 3 ->
 is_zero (Store.acc 8924%num (lane_store v))=true ->
 Store.acc 80513%num (lane_store w)=Store.acc 80513%num (lane_store v).
Proof.
 move=> A B Held.
 have Left:Store.acc 8356%num (lane_store w)=Store.acc 8356%num (lane_store v):=
   proj1 (CSRPortIssueCapture.CSRPortIssueCapture.locked v w) Held CSRPortIssueRegisters.CSRPortIssueRegisters.Left.
 have Func:Store.acc 8366%num (lane_store w)=Store.acc 8366%num (lane_store v):=
   proj1 (CSRPortIssueCapture.CSRPortIssueCapture.locked v w) Held CSRPortIssueRegisters.CSRPortIssueRegisters.Func.
 have I:=RFLoadIssue.step v w. rewrite Held /RFLoadIssue.held in I.
 have V:=PCPortRegisters.PCPortRegisters.snap v. have W:=PCPortRegisters.PCPortRegisters.snap w.
 unfold lane_store in Left,I,Func |- *.
 rewrite (path_value W _ _ _ _ RFLoadIssue.left) (path_value V _ _ _ _ RFLoadIssue.left) in Left.
 have VA:=RFJointAlignAddress.address v A. have WA:=RFJointAlignAddress.address w B.
 unfold lane_store in VA,WA.
 rewrite (RFJointAlignGate.actual W) (RFJointAlignGate.actual V)
  (RFJointAlignFunc.actual W B) (RFJointAlignFunc.actual V A) WA VA.
 by rewrite Func Left I.
Qed.
Print Assumptions stable.
End RFJointAlignHeld.
