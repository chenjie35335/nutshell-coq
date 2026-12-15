From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoFormalExpr.
From NutProof Require MDUDividerActualTransitions MDUDividerPackedObservation MDUDividerReceiptSkip.
Module MDUDividerReceiptComputeStep.








Theorem actual_compute_value choices k older i0 s0 i1 s1 tokens stores current
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)req:
 NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k s0 tokens stores current ->current=Some req ->
 Store.acc 44509%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 3 ->
 (0<NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)%Z ->
 (0<=to_Zpos(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))<2*NutProof.MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.radix*NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)%Z ->
 to_Zpos(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=
 NutProof.MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.next_packed(NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)(to_Zpos(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))).
Proof.
 move=>Ghost Current State Positive PackedBound.
 have History:=NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.projects choices k s0 tokens stores current Ghost.
 have[BM AM]:=NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.history_magnitudes choices k s0 tokens stores current older i0 before req Ghost Current.
 have[Born At]:=NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.history_sources choices k s0 tokens stores current Ghost req Current.
 have[ABound BBound]:=NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.born_bounds choices req Born.
 have[HighValue[LowValue Packed]]:=NutProof.MDUDividerPackedObservation.MDUDividerPackedObservation.actual_parts choices k s0 tokens stores older i0 before History.
 have HighBound:(to_Zpos(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))<2*NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)%Z.
 { rewrite HighValue. apply Z.div_lt_upper_bound;[exact NutProof.MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.radix_positive|nia]. }
 have BWidth:=MDUDividerDivisorWidth.MDUDividerDivisorWidth.history_width choices k s0 tokens stores History older i0 before.
 have Equal:size(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=size(zext 1(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))).
 { by rewrite(NutProof.MDUDividerPackedObservation.MDUDividerPackedObservation.high_width before)size_zext BWidth. }
 have LowWidth:=NutProof.MDUDividerPackedObservation.MDUDividerPackedObservation.low_width before.
 have DivisorValue:to_Zpos(zext 1(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)))=NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req by rewrite to_Zpos_zext BM.
 have DivisorBound:(0<to_Zpos(zext 1(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)))<=2^Z.of_nat 64)%Z.
 { rewrite DivisorValue. lia. }
 have TrialBound:(to_Zpos(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))<2*to_Zpos(zext 1(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))))%Z by rewrite DivisorValue.
 have Compare:=to_Zpos_leB_eqn(Logic.eq_sym Equal).
 rewrite(MDUDividerActualTransitions.MDUDividerActualTransitions.compute_transition choices k older i0 s0 i1 s1 tokens stores before after History State).
 rewrite(NutProof.MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.compute_value 64 _ _ _ Equal LowWidth DivisorBound TrialBound)Compare DivisorValue.
 change((2*(to_Zpos(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))*NutProof.MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.radix+to_Zpos(Store.acc 44518%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)))-
 (2*NutProof.MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.radix*NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req-1)*(if(NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req<=?to_Zpos(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)))%Z then 1 else 0))%Z=
 NutProof.MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.next_packed(NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)(to_Zpos(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)))).
 rewrite -Packed HighValue. reflexivity.
Qed.
(* This consumes an invariant at this exact actual prefix. It is a step
   lemma for the forthcoming same-Ghost induction, not an environment cut. *)
Theorem preserve choices k older i0 s0 i1 s1 tokens stores current
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)req count quotient:
 NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k s0 tokens stores current ->current=Some req ->
 Store.acc 44509%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 3 ->
 NutProof.MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.invariant(NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.dividend req)(NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)(NutProof.MDUDividerReceiptSkip.MDUDividerReceiptSkip.skip req)count(to_Zpos(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)))quotient ->
 (count<64)%Z ->
 NutProof.MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.invariant(NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.dividend req)(NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)(NutProof.MDUDividerReceiptSkip.MDUDividerReceiptSkip.skip req)(count+1)
 (to_Zpos(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)))
 (NutProof.MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.next_quotient(NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)(to_Zpos(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)))quotient).
Proof.
 move=>Ghost Current State Inv More.
 have Positive:=@NutProof.MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.divisor_positive(NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.dividend req)(NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)(NutProof.MDUDividerReceiptSkip.MDUDividerReceiptSkip.skip req)count _ quotient Inv.
 have Bound:=@NutProof.MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.packed_bounds(NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.dividend req)(NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)(NutProof.MDUDividerReceiptSkip.MDUDividerReceiptSkip.skip req)count _ quotient Inv.
 rewrite(actual_compute_value choices k older i0 s0 i1 s1 tokens stores current before after req Ghost Current State Positive Bound).
 exact(NutProof.MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.advance _ _ _ _ _ _ Inv More).
Qed.
Print Assumptions actual_compute_value.
Print Assumptions preserve.
End MDUDividerReceiptComputeStep.
