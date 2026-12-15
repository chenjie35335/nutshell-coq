From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTLSUCompletionRoute DUTIssueCaptureProgress EXWBCheckerTokenStep.
Module DUTLSUCompletionTokenHold.



Theorem incomplete_keeps_same_ex_token {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) k tokens id :
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)tokens ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
 Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 Store.acc 41741%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 8381%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=Some id.
Proof.
 intros [EX [WB Checker]] Slot FU Incomplete Reset Flush.
 have Consume:=DUTLSUCompletionRoute.DUTLSUCompletionRoute.lsu_incomplete_disables_consume view FU Incomplete.
 have Live:is_zero(Store.acc 8009%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { unfold NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied,NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.active in EX. rewrite Slot in EX. cbn in EX.
   case Z:(is_zero(Store.acc 8009%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
   rewrite Z in EX. discriminate EX. }
 have NoIssue:is_zero(Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { case Issue:(is_zero(Store.acc 8324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   have Advances:=DUTIssueCaptureProgress.ICP.issue_capture_with_live_ex_advances_wb choices phase previous inputs states view Issue Live.
   rewrite Consume in Advances. discriminate Advances. }
 unfold NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens. cbn[NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token]. rewrite Reset Flush NoIssue Consume. exact Slot.
Qed.
Print Assumptions incomplete_keeps_same_ex_token.
End DUTLSUCompletionTokenHold.
