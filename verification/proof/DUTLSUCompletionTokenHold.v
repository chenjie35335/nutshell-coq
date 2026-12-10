From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTLSUCompletionRoute DUTIssueCaptureProgress EXWBCheckerTokenStep.
Module DUTLSUCompletionTokenHold.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Theorem incomplete_keeps_same_ex_token {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) k tokens id :
 T.slot_validity(L.lane_store view)tokens ->T.ex_token tokens=Some id ->
 Store.acc 7967%num(L.lane_store view)=from_nat 3 1 ->
 Store.acc 41741%num(L.lane_store view)=[::false] ->
 is_zero(Store.acc 1297%num(L.lane_store view))=true ->
 is_zero(Store.acc 8381%num(L.lane_store view))=true ->
 T.ex_token(T.advance_tokens k(L.lane_store view)tokens)=Some id.
Proof.
 intros [EX [WB Checker]] Slot FU Incomplete Reset Flush.
 have Consume:=DUTLSUCompletionRoute.DUTLSUCompletionRoute.lsu_incomplete_disables_consume view FU Incomplete.
 have Live:is_zero(Store.acc 8009%num(L.lane_store view))=false.
 { unfold T.occupied,T.active in EX. rewrite Slot in EX. cbn in EX.
   case Z:(is_zero(Store.acc 8009%num(L.lane_store view)));last reflexivity.
   rewrite Z in EX. discriminate EX. }
 have NoIssue:is_zero(Store.acc 8324%num(L.lane_store view))=true.
 { case Issue:(is_zero(Store.acc 8324%num(L.lane_store view)));first reflexivity.
   have Advances:=DUTIssueCaptureProgress.ICP.issue_capture_with_live_ex_advances_wb choices phase previous inputs states view Issue Live.
   rewrite Consume in Advances. discriminate Advances. }
 unfold T.advance_tokens. cbn[T.ex_token]. rewrite Reset Flush NoIssue Consume. exact Slot.
Qed.
Print Assumptions incomplete_keeps_same_ex_token.
End DUTLSUCompletionTokenHold.
