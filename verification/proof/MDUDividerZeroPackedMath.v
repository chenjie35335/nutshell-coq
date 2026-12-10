From Coq Require Import ZArith Lia.
From NutProof Require MDUDividerPackedInvariantMath.
Module MDUDividerZeroPackedMath.
Open Scope Z_scope.
Module P:=MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.
Record invariant dividend count packed:Prop:={
 dividend_bounds:0<=dividend<P.radix;
 count_bounds:0<=count<=64;
 packed_identity:packed=(2*dividend+1)*2^count-1;
 packed_nonnegative:0<=packed
}.
Theorem initialize dividend:0<=dividend<P.radix ->invariant dividend 0(2*dividend).
Proof.
 intro Dividend. constructor.
 - exact Dividend.
 - lia.
 - change(2*dividend=(2*dividend+1)*1-1). ring.
 - lia.
Qed.
Theorem advance dividend count packed:
 invariant dividend count packed ->count<64 ->invariant dividend(count+1)(2*packed+1).
Proof.
 intros Inv More. destruct Inv as[Dividend Count Identity Nonnegative].
 constructor.
 - exact Dividend.
 - lia.
 - rewrite(P.power_next count ltac:(lia)),Identity. ring.
 - lia.
Qed.
Theorem precompute_bound dividend count packed:
 invariant dividend count packed ->count<64 ->0<=packed<P.radix*P.radix.
Proof.
 intros Inv More. destruct Inv as[Dividend Count Identity Nonnegative].
 pose proof P.radix_positive as Positive.
 assert(Power:0<2^count)by(apply Z.pow_pos_nonneg;lia).
 pose proof(Z.pow_le_mono_r 2(count+1)64 ltac:(lia)ltac:(lia))as DoubleBound.
 rewrite(P.power_next count ltac:(lia))in DoubleBound.
 change(2*2^count<=P.radix)in DoubleBound.
 assert(Factor:2*dividend+1<2*P.radix)by lia.
 assert(Product:(2*dividend+1)*2^count<2*P.radix*2^count).
 { exact((proj1(Z.mul_lt_mono_pos_r(2^count)(2*dividend+1)(2*P.radix)Power))Factor). }
 assert(Top:P.radix*(2*2^count)<=P.radix*P.radix).
 { apply Z.mul_le_mono_nonneg_l;lia. }
 split;[exact Nonnegative|nia].
Qed.
Theorem finish dividend packed:invariant dividend 64 packed ->
 packed mod P.radix=P.radix-1 /\(packed/P.radix)/2=dividend.
Proof.
 intro Inv. destruct Inv as[Dividend Count Identity Nonnegative].
 pose proof P.radix_positive as Positive.
 assert(Equation:packed=P.radix*(2*dividend)+(P.radix-1)).
 { change(packed=(2*dividend+1)*P.radix-1)in Identity. rewrite Identity. ring. }
 assert(Bounds:0<=P.radix-1<P.radix)by lia.
 assert(Division:packed/P.radix=2*dividend).
 { symmetry. exact(Z.div_unique_pos packed P.radix(2*dividend)(P.radix-1)Bounds Equation). }
 split.
 - symmetry. apply Z.mod_unique with(2*dividend);[left;exact Bounds|exact Equation].
 - rewrite Division. replace(2*dividend)with(dividend*2)by ring. rewrite Z.div_mul;lia.
Qed.
Print Assumptions initialize.
Print Assumptions advance.
Print Assumptions precompute_bound.
Print Assumptions finish.
End MDUDividerZeroPackedMath.
