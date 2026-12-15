From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require IMStrictCheckerOwnerWindow EXMemoryReportExecutionAncestorFacts.
Module IMStrictLinkedCheckerWindow.









Theorem previous_ex choices initial whole before after records owner:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after)=Some owner ->
 exists ex ex_records,NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex ex_records /\NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole ex before /\NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices ex)=Some owner.
Proof.
 move=>Past Second Slot.
 rewrite(NutProof.IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.checker_tokens choices initial whole before after Second)in Slot.
 case Reset:(is_zero(Store.acc 7922%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))in Slot;last discriminate Slot.
 destruct Past as[reset_inputs inputs states view Init Eval Prefix Trace|ex before ex_records Earlier First Eval].
 - discriminate Slot.
 - rewrite(NutProof.IMStrictCheckerOwnerWindow.IMStrictCheckerOwnerWindow.wb_tokens choices initial whole ex before First)in Slot.
   case Enabled:(is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices ex))) && is_zero(Store.acc 8320%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices ex))) && ~~is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices ex))))in Slot;last discriminate Slot.
   exists ex,ex_records. exact(conj Earlier(conj First Slot)).
Qed.
Lemma next_view choices initial whole before after:
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 exists view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before).+1)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after),
 NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after) /\NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after).
Proof. move=>Link. destruct Link. exists v1. split;reflexivity. Qed.
Theorem two_views choices initial whole ex before after:
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole ex before ->NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 exists (middle:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices ex).+1)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices ex)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before))
 (reference:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices ex).+2)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)),
 NutProof.ActualRegisterLane.ActualRegisterLane.lane_store middle=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before) /\NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after).
Proof.
 move=>First Second.
 have[middle[MiddleStore _]]:=next_view choices initial whole ex before First.
 have Cycle:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole ex before First.
 have Ref:exists reference:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices ex).+2)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after),NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after) /\NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state reference=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after).
 { rewrite -Cycle. exact(next_view choices initial whole before after Second). }
 destruct Ref as[reference[ReferenceStore _]].
 exists middle,reference. exact(conj MiddleStore ReferenceStore).
Qed.
Print Assumptions two_views.
End IMStrictLinkedCheckerWindow.
