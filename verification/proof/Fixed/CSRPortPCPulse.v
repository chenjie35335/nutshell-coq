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
From NutFixed Require Import RFPortJointWritePulse.
Module CSRPortPCPulse.
Import RFJointWritePulse.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MscratchWriteOwnerZero.MscratchWriteOwnerZero
 EventPortCommitRegisters.EventPortCommitRegisters.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition fires s:=is_zero (Store.acc 8322%num s) && ~~is_zero (Store.acc 8321%num s).
Theorem pulse {choices phase previous inputs states} (v:edge_view choices phase previous inputs states)
 {p j st} (u:edge_view choices p states j st) :
 ~~is_zero (Store.acc 11610%num (lane_store u))=fires (lane_store v) /\
 ~~is_zero (Store.acc 9959%num (lane_store u))=fires (lane_store v).
Proof.
 have S1:=PCPortRegisters.PCPortRegisters.snap v.
 have S2:=PCPortRegisters.PCPortRegisters.snap u.
 have Commit:=carry u ValidCommit _ (view_root v).
 rewrite (next v ValidCommit) /body /ref value_mux !value_ref value_literal in Commit.
 cbn [L.type_of_fexpr reg reset data lane_store] in Commit.
 rewrite (wire S1 _ _ (proj2 types)) in Commit.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes S2 _ _ (EventPortCommit.EventPortCommit.member lo_module_0_stmt_91716 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V.
 cbn [L.type_of_fexpr] in V.
 unfold lane_store, fires.
 rewrite (path_value S2 _ _ _ _ EventPortCommit.EventPortCommit.ref_valid) V
   (wire S2 _ _ CSRPortCursorBase.CSRPortCursorBase.enable_wire)
   (path_value S2 _ _ _ _ CSRPortCursorBase.CSRPortCursorBase.enable) Commit.
 have W:size (Store.acc 8321%num (C.current_values (view_state v)))= 1
    by rewrite (path_value S1 _ _ _ _ EventPortCommit.EventPortCommit.wb_valid) fit_uint_low size_low.
 unfold lane_store.
 generalize W. generalize (Store.acc 8321%num (C.current_values (view_state v))).
 case:(is_zero (Store.acc 8322%num (C.current_values (view_state v))));
  by move=> [|[|][|q qs]] //=.
Qed.
Print Assumptions pulse.
End CSRPortPCPulse.
