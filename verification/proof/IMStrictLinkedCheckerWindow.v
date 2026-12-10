From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require IMStrictCheckerOwnerWindow EXMemoryReportExecutionAncestorFacts.
Module IMStrictLinkedCheckerWindow.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module W:=IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module F:=LoFormalExpr.LoFormalExpr.
Theorem previous_ex choices initial whole before after records owner:
 S.execution choices initial whole before records ->P.link Q.LoadQueue choices initial whole before after ->
 T.checker_token(P.tokens choices after)=Some owner ->
 exists ex ex_records,S.execution choices initial whole ex ex_records /\P.link Q.LoadQueue choices initial whole ex before /\T.ex_token(P.tokens choices ex)=Some owner.
Proof.
 move=>Past Second Slot.
 rewrite(W.checker_tokens choices initial whole before after Second)in Slot.
 case Reset:(is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before))))in Slot;last discriminate Slot.
 destruct Past as[reset_inputs inputs states view Init Eval Prefix Trace|ex before ex_records Earlier First Eval].
 - discriminate Slot.
 - rewrite(W.wb_tokens choices initial whole ex before First)in Slot.
   case Enabled:(is_zero(Store.acc 1297%num(A.lane_store(P.actual choices ex))) && is_zero(Store.acc 8320%num(A.lane_store(P.actual choices ex))) && ~~is_zero(Store.acc 8256%num(A.lane_store(P.actual choices ex))))in Slot;last discriminate Slot.
   exists ex,ex_records. exact(conj Earlier(conj First Slot)).
Qed.
Lemma next_view choices initial whole before after:
 P.link Q.LoadQueue choices initial whole before after ->
 exists view:V.edge_view choices(F.Cycle(P.cycle choices before).+1)(P.states choices before)(P.inputs choices after)(P.states choices after),
 A.lane_store view=A.lane_store(P.actual choices after) /\V.view_state view=V.view_state(P.actual choices after).
Proof. move=>Link. destruct Link. exists v1. split;reflexivity. Qed.
Theorem two_views choices initial whole ex before after:
 P.link Q.LoadQueue choices initial whole ex before ->P.link Q.LoadQueue choices initial whole before after ->
 exists (middle:V.edge_view choices(F.Cycle(P.cycle choices ex).+1)(P.states choices ex)(P.inputs choices before)(P.states choices before))
 (reference:V.edge_view choices(F.Cycle(P.cycle choices ex).+2)(P.states choices before)(P.inputs choices after)(P.states choices after)),
 A.lane_store middle=A.lane_store(P.actual choices before) /\A.lane_store reference=A.lane_store(P.actual choices after).
Proof.
 move=>First Second.
 have[middle[MiddleStore _]]:=next_view choices initial whole ex before First.
 have Cycle:=PF.link_cycle Q.LoadQueue choices initial whole ex before First.
 have Ref:exists reference:V.edge_view choices(F.Cycle(P.cycle choices ex).+2)(P.states choices before)(P.inputs choices after)(P.states choices after),A.lane_store reference=A.lane_store(P.actual choices after) /\V.view_state reference=V.view_state(P.actual choices after).
 { rewrite -Cycle. exact(next_view choices initial whole before after Second). }
 destruct Ref as[reference[ReferenceStore _]].
 exists middle,reference. exact(conj MiddleStore ReferenceStore).
Qed.
Print Assumptions two_views.
End IMStrictLinkedCheckerWindow.
