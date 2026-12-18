From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot CheckerRows CheckerWiring
 EventPortCommit EventPortCommitRegisters CSRPortCursorBase.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import ActualTrapCommitFlush ActualEXFlush.
Module ActualEXNoDrain.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem current {choices p0 p1 p2 previous input state next_input next_state last_input last_state}
 (v:edge_view choices p0 previous input state)(w:edge_view choices p1 state next_input next_state)
 (u:edge_view choices p2 next_state last_input last_state):
 is_zero(Store.acc 8409%num(lane_store u))=false ->
 (~~is_zero(Store.acc 9943%num(lane_store u)) && ~~is_zero(Store.acc 9942%num(lane_store u)))=false.
Proof.
 move=> Entry. case Valid:(is_zero(Store.acc 9943%num(lane_store u)));first reflexivity.
 case Raised:(is_zero(Store.acc 9942%num(lane_store u)));first reflexivity.
 have Flush:=ActualTrapCommitFlush.ActualTrapCommitFlush.flush v w u Valid Raised.
 have Empty:=ActualEXFlush.ActualEXFlush.entry_clears w u Flush.
 have Link:=path_value(ActualEdgeSnapshot.ActualEdgeSnapshot.snap u)1 8409%num 7680%num[::94049]EventPortCommit.EventPortCommit.entry.
 have Zero:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit(Fuint 1)_ Empty.
 rewrite Link Zero in Entry. discriminate Entry.
Qed.
Print Assumptions current.
End ActualEXNoDrain.
