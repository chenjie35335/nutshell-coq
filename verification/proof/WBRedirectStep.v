From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require WBRedirectCapture WBRedirectFlush EXWBCheckerTokenStep DUTLiveTrap.
Module WBRedirectStep.
Theorem redirect_next_flush choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
 Store.acc 41699%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] ->
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before)) && is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store before))] /\
 Store.acc 8381%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before)) && is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store before))] /\
 Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before)) && is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store before))].
Proof.
 move=>Capture Redirect.
 have WBRedirect:=WBRedirectCapture.WBRedirectCapture.captured_redirect choices p0 p1 older i0 s0 i1 s1 before after Capture Redirect.
 have Flags:=WBRedirectFlush.WBRedirectFlush.redirected_wb_flush after WBRedirect.
 have Valid:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_valid_event choices p0 p1 older i0 s0 i1 s1 before after.
 unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.active in Valid.
 rewrite Capture /= andbT in Valid.
 by rewrite Valid in Flags.
Qed.
Theorem misalignment_next_flush choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] ->
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
 (Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] \/ Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true]) ->
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before)) && is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store before))] /\
 Store.acc 8381%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before)) && is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store before))] /\
 Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before)) && is_zero(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store before))].
Proof.
 move=>Live Flush Capture Fault.
 exact(redirect_next_flush choices p0 p1 older i0 s0 i1 s1 before after Capture(DUTLiveTrap.DUTLiveTrap.misalignment_redirect before Live Flush Fault)).
Qed.
Print Assumptions redirect_next_flush.
Print Assumptions misalignment_next_flush.
End WBRedirectStep.
