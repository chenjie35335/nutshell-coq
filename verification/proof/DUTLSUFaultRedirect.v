From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTPageFaultException DUTMisalignmentException DUTLiveTrap DUTTrapRedirect WBRedirectStep.
Module DUTLSUFaultRedirect.
Definition fault store := Store.acc 44973%num store=[::true] \/ Store.acc 44971%num store=[::true] \/ Store.acc 44972%num store=[::true].
Lemma fault_exception {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 fault(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 42038%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>[PF|Misaligned].
 - exact(DUTPageFaultException.DUTPageFaultException.pagefault_exception view PF).
 - exact(DUTMisalignmentException.DUTMisalignmentException.misalignment_exception view Misaligned).
Qed.
Theorem fault_redirect {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 fault(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 41699%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Live Flush Fault. apply(DUTTrapRedirect.DUTTrapRedirect.trap_redirect view).
 exact(DUTLiveTrap.DUTLiveTrap.exception_trap view Live Flush(fault_exception view Fault)).
Qed.
Theorem fault_next_flush choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] ->
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
 fault(ActualRegisterLane.ActualRegisterLane.lane_store before) ->
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before)) && is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store before))] /\
 Store.acc 8381%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before)) && is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store before))] /\
 Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before)) && is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store before))].
Proof.
 move=>Live Flush Capture Fault.
 exact(WBRedirectStep.WBRedirectStep.redirect_next_flush choices p0 p1 older i0 s0 i1 s1 before after Capture(fault_redirect before Live Flush Fault)).
Qed.
Print Assumptions fault_exception.
Print Assumptions fault_redirect.
Print Assumptions fault_next_flush.
End DUTLSUFaultRedirect.
