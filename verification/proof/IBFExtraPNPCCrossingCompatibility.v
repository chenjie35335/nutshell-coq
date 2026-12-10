From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require IBFExtraSamePacketPCAdvance IBFExtraWaitingPCSources ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module IBFExtraPNPCCrossingCompatibility.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Math:=IBFExtraSamePacketPCAdvance.IBFExtraSamePacketPCAdvance.
Module Extra:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.
Definition crossing_pc {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):=
 C.fit(Fuint 39)(cat(from_nat 3 6)(extract 38 3(Store.acc 46564%num(A.lane_store view)))).
Theorem actual_iff {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 51294%num(A.lane_store view)=from_nat 2 1 ->
 Store.acc 51292%num(A.lane_store view)=from_nat 3 2 ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->
 (crossing_pc view=low 39(LoFirrtl.addB_ext(Store.acc 51299%num(A.lane_store view))(from_nat 3 4)) <->
 extract 38 3(Store.acc 46564%num(A.lane_store view))=extract 38 3(Store.acc 46566%num(A.lane_store view))).
Proof.
 move=>State Offset Mask.
 have Width:size(cat(from_nat 3 6)(extract 38 3(Store.acc 46564%num(A.lane_store view))))= 39
 by rewrite size_cat size_from_nat size_extract.
 rewrite/crossing_pc(P.fit_at_width _ _ Width)(Extra.extra_pc view State Mask)Offset.
 change(cat(from_nat 3 6)(extract 38 3(Store.acc 46564%num(A.lane_store view)))=
 low 39(LoFirrtl.addB_ext(cat(from_nat 3 2)(extract 38 3(Store.acc 46566%num(A.lane_store view))))(from_nat 3 4)) <->
 extract 38 3(Store.acc 46564%num(A.lane_store view))=extract 38 3(Store.acc 46566%num(A.lane_store view))).
 rewrite(Math.two_plus_four _ (size_extract 38 3(Store.acc 46566%num(A.lane_store view)))).
 change(false::true::true::extract 38 3(Store.acc 46564%num(A.lane_store view))=
 false::true::true::extract 38 3(Store.acc 46566%num(A.lane_store view)) <->
 extract 38 3(Store.acc 46564%num(A.lane_store view))=extract 38 3(Store.acc 46566%num(A.lane_store view))).
 split;move=>Equal;[injection Equal;by intros|by rewrite Equal].
Qed.
Print Assumptions actual_iff.
End IBFExtraPNPCCrossingCompatibility.
