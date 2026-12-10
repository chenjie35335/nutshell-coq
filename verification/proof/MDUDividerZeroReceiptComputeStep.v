From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoFormalExpr.
From NutProof Require MDUDividerReceiptComputeStep MDUDividerZeroPackedMath.
Module MDUDividerZeroReceiptComputeStep.
Module G:=MDUDividerRequestGhost.MDUDividerRequestGhost.
Module A:=MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.
Module O:=MDUDividerPackedObservation.MDUDividerPackedObservation.
Module I:=MDUDividerZeroPackedMath.MDUDividerZeroPackedMath.
Module P:=MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.
Module BV:=MDUDividerBitvectorIteration.MDUDividerBitvectorIteration.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Lemma compute_zero_value high low_word:
 size high= 65 ->size low_word= 64 ->(to_Zpos high<P.radix)%Z ->
 to_Zpos(BV.compute_word 64 high low_word(zeros 65))=
 (2*(to_Zpos high*P.radix+to_Zpos low_word)+1)%Z.
Proof.
 move=>HighWidth LowWidth HighBound.
 have Same:size(zeros 65)=size high by rewrite size_zeros HighWidth.
 have Compare:=to_Zpos_leB_eqn Same.
 have Enough:leB(zeros 65)high=true.
 { rewrite Compare to_Zpos_zeros. apply Z.leb_le. exact(@to_Zpos_ge0 high). }
 have Sub:subB high(zeros 65)=high by rewrite -HighWidth subB0.
 unfold BV.compute_word,BV.reduced_word. rewrite Enough Sub.
 have LowValue:to_Zpos(low 64 high)=to_Zpos high.
 { rewrite -to_Zpos_mod_pow2. apply Z.mod_small. split;[exact(@to_Zpos_ge0 high)|exact HighBound]. }
 rewrite to_Zpos_cat to_Zpos_cat LowWidth LowValue.
 change((1+(to_Zpos low_word+to_Zpos high*P.radix)*2)%Z=(2*(to_Zpos high*P.radix+to_Zpos low_word)+1)%Z). ring.
Qed.
Theorem actual_compute_value choices k older i0 s0 i1 s1 tokens stores current
 (before:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)req:
 G.history choices k s0 tokens stores current ->current=Some req ->A.divisor req=0%Z ->
 Store.acc 44509%num(L.lane_store before)=from_nat 3 3 ->
 (0<=to_Zpos(Store.acc 44507%num(L.lane_store before))<P.radix*P.radix)%Z ->
 to_Zpos(Store.acc 44507%num(L.lane_store after))=(2*to_Zpos(Store.acc 44507%num(L.lane_store before))+1)%Z.
Proof.
 move=>Ghost Current Zero State Bound.
 have History:=G.projects choices k s0 tokens stores current Ghost.
 have PortZero:=proj1(A.divisor_zero_port choices k s0 tokens stores current older i0 before req Ghost Current)Zero.
 have DivisorZero:=proj2(MDUDividerRequestZero.MDUDividerRequestZero.divisor_zero_iff choices k s0 tokens stores current older i0 before req Ghost Current)PortZero.
 have[HighValue[LowValue Packed]]:=O.actual_parts choices k s0 tokens stores older i0 before History.
 have HighBound:(to_Zpos(Store.acc 44521%num(L.lane_store before))<P.radix)%Z.
 { rewrite HighValue. apply Z.div_lt_upper_bound;[exact P.radix_positive|exact(proj2 Bound)]. }
 rewrite(MDUDividerActualTransitions.MDUDividerActualTransitions.compute_transition choices k older i0 s0 i1 s1 tokens stores before after History State)DivisorZero.
 change(to_Zpos(BV.compute_word 64(Store.acc 44521%num(L.lane_store before))(Store.acc 44518%num(L.lane_store before))(zeros 65))=(2*to_Zpos(Store.acc 44507%num(L.lane_store before))+1)%Z).
 rewrite(compute_zero_value _ _ (O.high_width before)(O.low_width before)HighBound)-Packed. reflexivity.
Qed.
Theorem preserve choices k older i0 s0 i1 s1 tokens stores current
 (before:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)req count:
 G.history choices k s0 tokens stores current ->current=Some req ->A.divisor req=0%Z ->
 Store.acc 44509%num(L.lane_store before)=from_nat 3 3 ->
 I.invariant(A.dividend req)count(to_Zpos(Store.acc 44507%num(L.lane_store before))) ->(count<64)%Z ->
 I.invariant(A.dividend req)(count+1)(to_Zpos(Store.acc 44507%num(L.lane_store after))).
Proof.
 move=>Ghost Current Zero State Inv More.
 have Bound:=I.precompute_bound _ _ _ Inv More.
 rewrite(actual_compute_value choices k older i0 s0 i1 s1 tokens stores current before after req Ghost Current Zero State Bound).
 exact(I.advance _ _ _ Inv More).
Qed.
Print Assumptions compute_zero_value.
Print Assumptions actual_compute_value.
Print Assumptions preserve.
End MDUDividerZeroReceiptComputeStep.
