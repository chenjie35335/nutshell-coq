From Coq Require Import ZArith Lia.
Module MDUDividerPackedInvariantMath.
Open Scope Z_scope.
Definition radix:=2^64.
Definition digit divisor packed:=if divisor<=?packed/radix then 1 else 0.
Definition next_packed divisor packed:=2*packed-(2*radix*divisor-1)*digit divisor packed.
Definition next_quotient divisor packed quotient:=2*quotient+digit divisor packed.
Lemma radix_positive:0<radix.
Proof. unfold radix. apply Z.pow_pos_nonneg;lia. Qed.
Lemma digit_bounds divisor packed:0<=digit divisor packed<=1.
Proof. unfold digit. destruct(divisor<=?packed/radix);lia. Qed.
Lemma high_bound_to_packed divisor packed:
 0<=packed ->0<=packed/radix<2*divisor ->0<=packed<2*radix*divisor.
Proof.
 intros Nonnegative Bound.
 pose proof radix_positive as Positive.
 pose proof(Z.mod_pos_bound packed radix Positive)as Rem.
 pose proof(Z.div_mod packed radix ltac:(lia))as Decompose.
 split;[exact Nonnegative|nia].
Qed.
Lemma step_bounds divisor packed:
 0<divisor ->0<=packed<2*radix*divisor ->
 0<=next_packed divisor packed<2*radix*divisor.
Proof.
 intros Divisor Bound. pose proof radix_positive as Positive.
 pose proof(Z.mod_pos_bound packed radix Positive)as Rem.
 pose proof(Z.div_mod packed radix ltac:(lia))as Decompose.
 assert(High:0<=packed/radix<2*divisor).
 { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
 unfold next_packed,digit.
 destruct(divisor<=?packed/radix)eqn:Enough.
 - apply Z.leb_le in Enough.
   assert(Top:radix*(packed/radix-divisor+1)<=radix*divisor)by(apply Z.mul_le_mono_nonneg_l;lia).
   change(0<=2*packed-(2*radix*divisor-1)*1<2*radix*divisor). nia.
 - apply Z.leb_gt in Enough.
   assert(Top:radix*(packed/radix+1)<=radix*divisor)by(apply Z.mul_le_mono_nonneg_l;lia).
   change(0<=2*packed-(2*radix*divisor-1)*0<2*radix*divisor). nia.
Qed.
Lemma power_next exponent:0<=exponent ->2^(exponent+1)=2*2^exponent.
Proof. intro Bound. rewrite Z.pow_add_r by lia. change(2^exponent*2=2*2^exponent). ring. Qed.
Record invariant dividend divisor start count packed quotient:Prop:={
 divisor_positive:0<divisor;
 count_bounds:0<=start /\start<=count<=64;
 quotient_bounds:0<=quotient<2^(count-start);
 packed_identity:packed=2*dividend*2^count-(2*radix*divisor-1)*quotient;
 packed_bounds:0<=packed<2*radix*divisor
}.
Theorem initialize dividend divisor start:
 0<=dividend ->0<divisor ->0<=start<=63 ->
 0<=(2*dividend*2^start)/radix<2*divisor ->
 invariant dividend divisor start start(2*dividend*2^start)0.
Proof.
 intros Dividend Divisor Start High.
 assert(Power:0<2^start)by(apply Z.pow_pos_nonneg;lia).
 constructor.
 - exact Divisor.
 - split;lia.
 - rewrite Z.sub_diag. change(0<=0<1). lia.
 - ring.
 - apply high_bound_to_packed;[nia|exact High].
Qed.
Theorem advance dividend divisor start count packed quotient:
 invariant dividend divisor start count packed quotient ->count<64 ->
 invariant dividend divisor start(count+1)(next_packed divisor packed)(next_quotient divisor packed quotient).
Proof.
 intros Inv More. destruct Inv as[Divisor Count Quotient Identity Packed].
 pose proof(digit_bounds divisor packed)as Digit.
 assert(Exponent:0<=count-start)by lia.
 assert(CountNonnegative:0<=count)by lia.
 pose proof(power_next(count-start)Exponent)as QuotientPower.
 pose proof(power_next count CountNonnegative)as CountPower.
 constructor.
 - exact Divisor.
 - split;lia.
 - unfold next_quotient.
   replace(count+1-start)with(count-start+1)by lia.
   rewrite QuotientPower. lia.
 - unfold next_packed,next_quotient. rewrite CountPower, Identity. ring.
 - exact(step_bounds divisor packed Divisor Packed).
Qed.
Theorem terminal_components dividend divisor packed quotient:
 0<divisor ->0<=quotient<radix ->0<=packed<2*radix*divisor ->
 packed=2*radix*(dividend-divisor*quotient)+quotient ->
 quotient=dividend/divisor /\
 (packed/radix)/2=dividend mod divisor /\
 packed mod radix=quotient.
Proof.
 intros Divisor Quotient Packed Identity.
 pose proof radix_positive as Positive.
 set(remainder:=dividend-divisor*quotient).
 assert(PackedIdentity:packed=2*radix*remainder+quotient)by(unfold remainder;exact Identity).
 assert(Bounds:0<=remainder<divisor)by nia.
 assert(DividendIdentity:dividend=divisor*quotient+remainder)by(unfold remainder;ring).
 assert(Division:quotient=dividend/divisor).
 { exact(Z.div_unique_pos _ _ _ _ Bounds DividendIdentity). }
 assert(Modulo:dividend mod divisor=remainder).
 { symmetry. apply Z.mod_unique with quotient;[left;exact Bounds|exact DividendIdentity]. }
 assert(PackedDivision:packed/radix=2*remainder).
 { symmetry. exact(Z.div_unique_pos packed radix(2*remainder)quotient Quotient ltac:(nia)). }
 assert(PackedModulo:packed mod radix=quotient).
 { symmetry. apply Z.mod_unique with(2*remainder);[left;exact Quotient|nia]. }
 split;[exact Division|]. split;[|exact PackedModulo].
 rewrite PackedDivision, Modulo.
 replace(2*remainder)with(remainder*2)by ring.
 rewrite Z.div_mul;lia.
Qed.
Theorem finish dividend divisor start packed quotient:
 invariant dividend divisor start 64 packed quotient ->
 quotient=dividend/divisor /\
 (packed/radix)/2=dividend mod divisor /\
 packed mod radix=quotient.
Proof.
 intros Inv. destruct Inv as[Divisor Count Quotient Identity Packed].
 assert(Exponent:0<=64-start<=64)by lia.
 pose proof(Z.pow_le_mono_r 2(64-start)64 ltac:(lia)ltac:(lia))as Power.
 assert(Width:0<=quotient<radix)by(unfold radix;lia).
 apply terminal_components;[exact Divisor|exact Width|exact Packed|].
 unfold radix in Identity|-*. rewrite Identity. ring.
Qed.
Print Assumptions initialize.
Print Assumptions advance.
Print Assumptions terminal_components.
Print Assumptions finish.
End MDUDividerPackedInvariantMath.
