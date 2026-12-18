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
From NutFixed Require Import RFPortJointReadRows RFPortJointReadTree RFPortJointReadMask RFPortJointReadValid
 RFPortJointReady RFPortJointReadyCone RFPortJointLoadPulse.
Module RFJointRelease.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma active : is_zero (Store.acc 9943%num s)=false -> is_zero (Store.acc 11610%num s)=false.
Proof.
 move=> E.
 have Path:=path_value snap _ _ _ _ CSRPortCursorBase.CSRPortCursorBase.enable.
 have Len:size (Store.acc 9943%num s) = 1 by rewrite Path fit_uint_low size_low.
 have High:=EventPortCommit.EventPortCommit.bit_true _ Len E.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (EventPortCommit.EventPortCommit.member lo_module_0_stmt_91716 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V.
 cbn [LoFirrtl.type_of_fexpr] in V.
 by rewrite (path_value snap _ _ _ _ EventPortCommit.EventPortCommit.ref_valid) V
   (wire snap _ _ CSRPortCursorBase.CSRPortCursorBase.enable_wire) High.
Qed.
Lemma bubble : is_zero (Store.acc 11610%num s)=true -> RFJointLoadPulse.release s=false.
Proof.
 move=> Off.
 have Unique:@RFJointReadTree.onehot state.
 { move=> a b Left Right. exact (RFJointReadMask.disjoint a b _
     (RFJointReadMask.from_gate snap a Left) (RFJointReadMask.from_gate snap b Right)). }
 have [Ty _]:=RFJointReadTree.tree snap _ Unique RFJointReadTree.connected.
 have Fallback:=S.nodes snap _ _ RFJointReadTree.fallback.
 have Driver:=S.nodes snap _ _ RFJointReadValid.final_driver.
 have [T U]:=RFJointReadTree.choose 19044%num 11610%num 19187%num 19186%num Driver Ty (proj1 Fallback).
 have [_ A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ RFJointReadValid.alias) Logic.eq_refl.
 have [_ Zero]:=node_legacy _ _ _ _ _ _ _ Fallback Logic.eq_refl.
 change (Store.acc 13841%num s=C.fit (TE.vtyp 19044%num te) (Store.acc 19044%num s)) in A.
 have Not:is_zero (Store.acc 9943%num s)=true.
 { case E:(is_zero _);first reflexivity. have Bad:=active E. by rewrite Bad in Off. }
 rewrite /RFJointLoadPulse.release /RFJointReady.requested /RFJointReady.event /RFJointReadyCone.request.
 by rewrite Not (path_value snap _ _ _ _ RFJointReadValid.route) A T U Off Zero.
Qed.
End Snapshot.
Theorem stalled {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2) :
 is_zero (Store.acc 8856%num (lane_store v))=true ->
 RFJointLoadPulse.release (lane_store u)=false.
Proof.
 move=> Idle. apply (bubble (PCPortRegisters.PCPortRegisters.snap u)).
 case E:(is_zero _);first reflexivity.
 have [Fire _]:=EventPortCommit.EventPortCommit.commit_capture v w u E.
 by rewrite Fire in Idle.
Qed.
Print Assumptions stalled.
End RFJointRelease.
