From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require IBFExtraWaitingPCSources ActualFlatEdgeView ActualRegisterLane.
Module IBFCompressedSamePacketPCAdvance.



Lemma upper_zero_adder upper:
 full_adder_zip false(extzip0 upper[::])=(false,upper).
Proof. rewrite /extzip0 extzip_zip /= ?subn0 ?sub0n ?cats0. exact(adcB0 upper). Qed.
Lemma raw_two_plus_four upper (upper_half:bool):
 LoFirrtl.addB_ext(cat(from_nat 3(if upper_half then 4 else 0))upper)(from_nat 2 2)=rcons(cat(from_nat 3(if upper_half then 6 else 2))upper)false.
Proof.
 destruct upper_half.
 - change(LoFirrtl.addB_ext([::false;false;true]++upper)[::false;true]=rcons([::false;true;true]++upper)false).
   unfold LoFirrtl.addB_ext,LoFirrtl.adcB_ext,LoFirrtl.full_adder_ext.
   cbn [from_nat joinlsb cat extzip0 extzip full_adder_zip bool_adder].
   have Zero:=adcB0 (true::upper). rewrite /adcB /full_adder /zeros in Zero. rewrite Zero. reflexivity.
 - change(LoFirrtl.addB_ext([::false;false;false]++upper)[::false;true]=rcons([::false;true;false]++upper)false).
   unfold LoFirrtl.addB_ext,LoFirrtl.adcB_ext,LoFirrtl.full_adder_ext.
   cbn [from_nat joinlsb cat extzip0 extzip full_adder_zip bool_adder].
   have Zero:=adcB0 (false::upper). rewrite /adcB /full_adder /zeros in Zero. rewrite Zero. reflexivity.
Qed.
Lemma two_plus_four upper (upper_half:bool):size upper= 36 ->
 low 39(LoFirrtl.addB_ext(cat(from_nat 3(if upper_half then 4 else 0))upper)(from_nat 2 2))=cat(from_nat 3(if upper_half then 6 else 2))upper.
Proof.
 move=>Width. rewrite raw_two_plus_four -cats1.
 apply low_size_cat. by rewrite size_cat size_from_nat Width.
Qed.
(* The same-packet upper-PC condition is a local transition obligation. It is
   not an execution-domain assumption: a consumed packet needs its new route. *)
Theorem extra_two_to_six {choices p0 p1 older i0 s0 i1 s1}
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)(upper_half:bool):
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 2 1 ->
 Store.acc 51292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3(if upper_half then 4 else 0) ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 1 ->
 Store.acc 51292%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 3(if upper_half then 6 else 2) ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false] ->
 extract 38 3(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=
 extract 38 3(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)) ->
 Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=
 low 39(LoFirrtl.addB_ext(Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))(from_nat 2 2)).
Proof.
 move=>State0 Offset0 Flush0 State1 Offset1 Flush1 Same.
 rewrite(NutProof.IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.extra_pc before State0 Flush0)(NutProof.IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.extra_pc after State1 Flush1)Offset0 Offset1.
 change(cat(from_nat 3(if upper_half then 6 else 2))(extract 38 3(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)))=
 low 39(LoFirrtl.addB_ext(cat(from_nat 3(if upper_half then 4 else 0))(extract 38 3(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))))(from_nat 2 2))).
 rewrite -Same two_plus_four;[reflexivity|exact(size_extract _ _ _)].
Qed.
Print Assumptions extra_two_to_six.
End IBFCompressedSamePacketPCAdvance.
