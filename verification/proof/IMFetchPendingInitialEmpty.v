From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchPhysicalRequestOrder FetchQueueInitialization FetchQueueRegisterBindings.
Module IMFetchPendingInitialEmpty.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=LoCircuit.LoCircuit.
Module O:=IMFetchPhysicalRequestOrder.IMFetchPhysicalRequestOrder.
Module J:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Module B:=FetchQueueRegisterBindings.FetchQueueRegisterBindings.
Module I:=FetchQueueInitialization.FetchQueueInitialization.
Theorem actual_empty choices reset_inputs initial inputs states
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 O.queued choices(P.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None)J.cleared=[::].
Proof.
 move=>Init.
 have[hr[HR[_ Head]]]:=I.head_initial_zero choices reset_inputs initial Init.
 have[tr[TR[_ Tail]]]:=I.tail_initial_zero choices reset_inputs initial Init.
 have[fr[FR[_ Full]]]:=I.full_initial_zero choices reset_inputs initial Init.
 have CH:=A.lane_current_carry view 47263%num 2 46400%num B.head_decl_prefix B.head_decl_suffix hr HR B.head_decl_split B.head_decl_after I.head_pending_frame.
 have CT:=A.lane_current_carry view 47261%num 2 46400%num B.tail_decl_prefix B.tail_decl_suffix tr TR B.tail_decl_split B.tail_decl_after I.tail_pending_frame.
 have CF:=A.lane_current_carry view 47259%num 1 46400%num B.full_decl_prefix B.full_decl_suffix fr FR B.full_decl_split B.full_decl_after I.full_pending_frame.
 rewrite/O.queued. cbn[P.actual P.point_of]. rewrite CH CT CF Head Tail Full. reflexivity.
Qed.
Print Assumptions actual_empty.
End IMFetchPendingInitialEmpty.
