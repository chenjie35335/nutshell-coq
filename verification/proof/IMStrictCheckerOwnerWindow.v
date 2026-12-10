From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require LoadSynchronizedReceiptExecution EXMemoryReportExecutionAncestorFacts.
Module IMStrictCheckerOwnerWindow.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Lemma checker_tokens choices initial whole before after:
 P.link Q.LoadQueue choices initial whole before after ->
 T.checker_token(P.tokens choices after)=if is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before)))then T.wb_token(P.tokens choices before)else None.
Proof. move=>Link. destruct Link. reflexivity. Qed.
Lemma wb_tokens choices initial whole before after:
 P.link Q.LoadQueue choices initial whole before after ->
 T.wb_token(P.tokens choices after)=if is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before))) && is_zero(Store.acc 8320%num(A.lane_store(P.actual choices before))) && ~~is_zero(Store.acc 8256%num(A.lane_store(P.actual choices before)))then T.ex_token(P.tokens choices before)else None.
Proof. move=>Link. destruct Link. reflexivity. Qed.
(* The two predecessor points come from this SAME inductive execution.
   Neither state equality nor matching owner ids joins independent histories. *)
Theorem actual_window choices initial whole after records owner:
 S.execution choices initial whole after records ->T.checker_token(P.tokens choices after)=Some owner ->
 exists ex wb ex_records wb_records,
 S.execution choices initial whole ex ex_records /\S.execution choices initial whole wb wb_records /\
 P.link Q.LoadQueue choices initial whole ex wb /\P.link Q.LoadQueue choices initial whole wb after /\
 T.ex_token(P.tokens choices ex)=Some owner /\T.wb_token(P.tokens choices wb)=Some owner.
Proof.
 move=>Execution Slot.
 destruct Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|middle after middle_records Past Second Eval2].
 - discriminate Slot.
 - have WBSlot:=checker_tokens choices initial whole middle after Second.
   rewrite WBSlot in Slot.
   case Reset:(is_zero(Store.acc 7922%num(A.lane_store(P.actual choices middle))))in Slot;last discriminate Slot.
   have Saved:=Past.
   destruct Past as[reset_inputs inputs states view Init Eval Prefix Trace0|before middle ex_records Earlier First Eval1].
   + discriminate Slot.
   + have EXSlot:=wb_tokens choices initial whole before middle First.
     rewrite EXSlot in Slot.
     case Enabled:(is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before))) && is_zero(Store.acc 8320%num(A.lane_store(P.actual choices before))) && ~~is_zero(Store.acc 8256%num(A.lane_store(P.actual choices before))))in Slot;last discriminate Slot.
     exists before,middle,ex_records,
      (LoadDataReceiptHistory.LoadDataReceiptHistory.advance
       (MemoryQueueHistory.MemoryQueueHistory.event_of Q.LoadQueue(V.view_state(P.actual choices middle)))
       (P.entry choices middle)(LoadDataQueueContents.LoadDataQueueContents.payload(V.view_state(P.actual choices middle)))ex_records).
     split;first exact Earlier. split;first exact Saved. split;first exact First. split;first exact Second.
     split;first exact Slot.
     by rewrite EXSlot Enabled Slot.
Qed.
Print Assumptions actual_window.
End IMStrictCheckerOwnerWindow.
