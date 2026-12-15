From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMStrictLinkedCheckerWindow.
From NutProof Require IMCExceptionSystemSlot IMCExceptionSystemBreakPage IMCExceptionSystemVector IMCExceptionCursorLedger.
Module IMCExceptionAccessEvent.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionSystemVector.IMCExceptionSystemVector.
Import IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.
Import IMCExceptionSystemSlot.IMCExceptionSystemSlot.
Local Opaque TE.vtyp Store.acc.

(* The exception vector raises an event even if some other cause wins.
   A breakpoint has higher priority than an instruction access fault. *)
Lemma access_trap {choices p previous inputs states} (v:edge_view choices p previous inputs states) :
 Store.acc 8009%num (lane_store v)=[::true] ->
 Store.acc 7951%num (lane_store v)=[::false] ->
 is_zero(Store.acc 41530%num (lane_store v))=false ->
 Store.acc 42680%num (lane_store v)=[::true].
Proof.
 move=>Live Flush Access.
 have Bit:Store.acc 43255%num (lane_store v)=[::true] by rewrite (guard1 v) /high Access.
 have Fault:Store.acc 42038%num (lane_store v)=[::true].
 { rewrite (guard1 v) in Bit. rewrite (raised v).
   case Zero:(is_zero(orB (internal v) (payload v)));last reflexivity.
   have Eq:extract 1 1 (orB (internal v) (payload v))=[::true] := Bit.
   have Len:size (orB (internal v) (payload v)) = 16 by reflexivity.
   rewrite (is_zero_zeros Zero) Len in Eq. discriminate Eq. }
 have Valid:=IMCExceptionFaultOwnerPayload.IMCExceptionFaultOwnerPayload.active_to_live v Live Flush.
 have [_ [_ [Trap _]]]:=IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.control v.
 by rewrite Fault Valid in Trap.
Qed.

Theorem observed choices initial whole (ex before after:point choices) :
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole ex before ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 9772%num(wires after))=false ->
 is_zero(Store.acc 41530%num(wires ex))=false ->
 Store.acc 8462%num(wires after)=[::true].
Proof.
 move=>L0 L1 Valid Access.
 have [middle _]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L0.
 have [obs [O _]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.next_view _ _ _ _ _ L1.
 unfold wires in Valid|-*. rewrite -O in Valid|-*.
 have Commit:Store.acc 9772%num(lane_store obs)=[::true].
 { rewrite (commit_slot (actual choices ex) middle obs) in Valid |- *.
   exact(IMCExceptionSystemBreakPage.IMCExceptionSystemBreakPage.valid_bit _ Valid). }
 have [Live [Flush [_ Delayed]]]:=slot (actual choices ex) middle obs Commit.
 exact(Delayed (access_trap (actual choices ex) Live Flush Access)).
Qed.
End IMCExceptionAccessEvent.
