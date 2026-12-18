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
From NutFixed Require Import RFPortJointEntryHistory RFPortJointWritePulse.
Module RFJointHazardReset.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Section Step.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Section Issue.
Import CSRPortEntryRegister.CSRPortEntryRegister.
Theorem issue :
 is_zero (Store.acc 7680%num (lane_store w))=false ->
 is_zero (Store.acc 8544%num (lane_store v))=true.
Proof.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have Hold:=carry w Entry _ (view_root v).
 rewrite (next v Entry) /body /ref value_mux !value_ref value_literal in Hold.
 cbn [LoFirrtl.type_of_fexpr reg width lane_store] in Hold.
 rewrite (RFJointEntryHistory.width7679 Snap) in Hold.
 unfold lane_store. rewrite Hold (path_value Snap _ _ _ _ RFJointWritePulse.isu).
 case L:(is_zero (Store.acc 1297%num _));last discriminate.
 by move=> _;exact (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ L).
Qed.
End Issue.
Section WB.
Import EventPortCommitRegisters.EventPortCommitRegisters.
Theorem wb :
 is_zero (Store.acc 7568%num (lane_store w))=false ->
 is_zero (Store.acc 8544%num (lane_store v))=true.
Proof.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have [T _]:=EventPortCommit.EventPortCommit.valid_mux Snap.
 have Hold:=carry w ValidWB _ (view_root v).
 rewrite (next v ValidWB) /body /ref value_mux !value_ref value_literal in Hold.
 cbn [LoFirrtl.type_of_fexpr reg width lane_store reset data] in Hold.
 rewrite T in Hold.
 unfold lane_store. rewrite Hold (path_value Snap _ _ _ _ RFJointWritePulse.isu).
 case L:(is_zero (Store.acc 1297%num _));last discriminate.
 by move=> _;exact (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ L).
Qed.
End WB.
End Step.
Import EventPortCommitRegisters.EventPortCommitRegisters.
Theorem last {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2) :
 is_zero (Store.acc 11610%num (lane_store u))=false ->
 is_zero (Store.acc 8544%num (lane_store v))=true.
Proof.
 move=> Active. have /andP[_ /andP[A _]]:=EventPortCommit.EventPortCommit.bits1.
 have En:=EventPortCommit.EventPortCommit.from_reference (PCPortRegisters.PCPortRegisters.snap u) Active.
 have M:=live w ValidCommit u (wire (PCPortRegisters.PCPortRegisters.snap w) _ _ A) En.
 cbn [data lane_store] in M.
 rewrite (path_value (PCPortRegisters.PCPortRegisters.snap w) _ _ _ _ EventPortCommit.EventPortCommit.wb_valid) in M.
 exact (wb v w (EventPortCommit.EventPortCommit.unfit _ _ (EventPortCommit.EventPortCommit.unfit _ _ M))).
Qed.
Print Assumptions issue.
Print Assumptions last.
End RFJointHazardReset.
