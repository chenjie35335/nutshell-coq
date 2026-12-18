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
From NutFixed Require Import RFPortJointFlushLine RFPortJointBits RFPortJointNoAGates.
From NutFixed Require Import RFPortJointHazardClean RFPortJointScoreRegister RFPortJointScoreSet RFPortJointScoreUpdate RFPortJointWritePulse.
Module RFJointScoreCarry.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFJointScoreRegister RFJointBits RFJointScoreUpdate.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs.
Section Step.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x := (lane_store v).
Local Notation y := (lane_store w).
Lemma typed:TE.vtyp 81182%num (view_types v)=Fuint 32.
Proof.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have [X _]:=shift Snap 81241%num 81248%num 1 31 _ m81241 (raw Snap _ _ 31 1 m81248).
 have [Y _]:=shift Snap 81240%num 81242%num 1 31 _ m81240 (raw Snap _ _ 31 1 m81242).
 have D:=proj1 (S.nodes Snap _ _ (find_member _ m81182)).
 cbn [LoFirrtl.type_of_fexpr] in D. rewrite X Y in D. exact D.
Qed.
Lemma width:size (Store.acc 81183%num y)=32.
Proof.
 rewrite (current_carry w _ (view_root v)) (next_value v typed).
 case:(is_zero _);[rewrite fit_uint_low size_low|rewrite size_zeros];reflexivity.
Qed.
Theorem actual : size (Store.acc 81183%num x)=32 -> is_zero (Store.acc 7680%num y)=false ->
 Store.acc 81183%num y=RFJointScoreUpdate.next x.
Proof.
 move=> Width Live.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have [R [Off _]]:=RFJointHazardClean.clean v w Live.
 have Clear:=RFJointScoreSet.clear Snap Off.
 have [_ [Eq N]]:=RFJointScoreUpdate.data Snap Width Clear.
 rewrite (current_carry w _ (view_root v)) (next_value v typed).
 unfold lane_store in *.
 rewrite (path_value Snap _ _ _ _ RFJointWritePulse.isu)
  (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ R) Eq.
 exact (fit_at_width _ _ N).
Qed.
End Step.
Print Assumptions actual.
End RFJointScoreCarry.
