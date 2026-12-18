From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot CheckerRows CheckerWiring
 EventPortCommit EventPortCommitRegisters CSRPortCursorBase.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import CSRPortEntryRegister UIntResetMuxZero UIntActiveMuxZero.
Module ActualEXFlush.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Lemma present:List.In lo_module_0_stmt_93369 lo_module_0_stmts.
Proof. have B:all(fun j=>j<size lo_module_0_stmts)[::93369]. { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::93369]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|change(List.In lo_module_0_stmt_93369 [::lo_module_0_stmt_93369]); by left]. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem entry_clears {choices p0 p1 previous input state next_input next_state}
 (v:edge_view choices p0 previous input state)(w:edge_view choices p1 state next_input next_state):
 is_zero(Store.acc 8981%num(lane_store v))=false ->is_zero(Store.acc 7680%num(lane_store w))=true.
Proof.
 move=> Flush.
 have[_ Word]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices p0[::]
 (view_types v)(lane_store v)7679%num _ (view_nodes v _ _ (snode_is_pending _ _ _ present))Logic.eq_refl.
 have DataZero:is_zero(Store.acc 7679%num(lane_store v))=true.
 { rewrite Word. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
   exact(UIntActiveMuxZero.UIntActiveMuxZero.value_zero_on_set _ _ 8981%num 8980%num 1 [::false] Logic.eq_refl Flush). }
 rewrite(CSRPortEntryRegister.CSRPortEntryRegister.carry w CSRPortEntryRegister.CSRPortEntryRegister.Entry _ (view_root v))
 (CSRPortEntryRegister.CSRPortEntryRegister.next v CSRPortEntryRegister.CSRPortEntryRegister.Entry).
 apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
 unfold CSRPortEntryRegister.CSRPortEntryRegister.body,CSRPortEntryRegister.CSRPortEntryRegister.ref.
 apply(UIntResetMuxZero.UIntResetMuxZero.value_zero_on_clear _ _ 1297%num 7679%num 1 [::false] Logic.eq_refl).
 move=> _. exact DataZero.
Qed.
Theorem no_launch {choices p0 p1 previous input state next_input next_state}
 (v:edge_view choices p0 previous input state)(w:edge_view choices p1 state next_input next_state):
 is_zero(Store.acc 8981%num(lane_store v))=false ->is_zero(Store.acc 8856%num(lane_store w))=true.
Proof.
 move=> Flush. have Empty:=entry_clears v w Flush.
 case Fire:(is_zero(Store.acc 8856%num(lane_store w)));first reflexivity.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap w.
 have Live:=EventPortCommit.EventPortCommit.from_capture Snap Fire.
 have Entry:=path_value Snap 1 8409%num 7680%num [::94049]EventPortCommit.EventPortCommit.entry.
 have Zero:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit(Fuint 1)_ Empty.
 rewrite Live in Entry. have Bad:=f_equal is_zero Entry. rewrite Zero in Bad. discriminate Bad.
Qed.
Print Assumptions entry_clears.
Print Assumptions no_launch.
End ActualEXFlush.
