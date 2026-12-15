From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require EXMemoryReportExecutionAncestorFacts EXMemoryObservedOldHead.
From NutProof Require IMCExceptionPartialSlot IMCExceptionFaultOwnerValid.
Module IMCExceptionReceiptQuiet.









Lemma next_view q choices initial whole before after:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole before after ->
 exists view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before).+1)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after),
 ActualRegisterLane.ActualRegisterLane.lane_store view=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after) /\ActualFlatEdgeView.ActualFlatEdgeView.view_state view=ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after).
Proof. move=>Link. destruct Link. exists v1. split;reflexivity. Qed.
Theorem two_views q choices initial whole ex before after:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole ex before ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole before after ->
 exists (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices ex).+1)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices ex)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before))
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices ex).+2)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after)),
 ActualRegisterLane.ActualRegisterLane.lane_store middle=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before) /\ActualRegisterLane.ActualRegisterLane.lane_store reference=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after).
Proof.
 move=>First Second.
 have[middle[MiddleStore _]]:=next_view q choices initial whole ex before First.
 have Cycle:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle q choices initial whole ex before First.
 have Ref:exists reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices ex).+2)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after),ActualRegisterLane.ActualRegisterLane.lane_store reference=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after) /\ActualFlatEdgeView.ActualFlatEdgeView.view_state reference=ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after).
 { rewrite -Cycle. exact(next_view q choices initial whole before after Second). }
 destruct Ref as[reference[ReferenceStore _]].
 exists middle,reference. exact(conj MiddleStore ReferenceStore).
Qed.

Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionPartialSlot.IMCExceptionPartialSlot.
(* A local consequence of the ordinary checker branch. An event in the
   immediately preceding or following instruction is unrestricted. *)
Theorem ordinary q choices initial whole ex obs:
 IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole ->
 ancestor q choices initial whole 2 ex obs ->
 is_zero (Store.acc 1297%num (store ex))=true ->
 Store.acc 8462%num (store obs)=[::false] ->
 is_zero (Store.acc 42680%num (store ex))=true.
Proof.
 move=> Startup Chain Clear Ordinary.
 have [wb [First Last]]:=EXMemoryObservedOldHead.EXMemoryObservedOldHead.two_links _ _ _ _ _ _ Chain.
 have [middle [reference [Middle Ref]]]:=two_views _ _ _ _ _ _ _ First Last.
 have ClearWB:=after_reset _ _ _ _ _ _ Startup First.
 have Event:=IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.event_valid (actual choices ex) middle reference.
 unfold store in Clear,ClearWB,Ordinary|-*.
 rewrite Middle Ref Clear ClearWB /= in Event.
 rewrite Ordinary in Event.
 case Trap:(is_zero (Store.acc 42680%num (ActualRegisterLane.ActualRegisterLane.lane_store (actual choices ex))));first reflexivity.
 rewrite Trap in Event. discriminate Event.
Qed.
Print Assumptions ordinary.
End IMCExceptionReceiptQuiet.
