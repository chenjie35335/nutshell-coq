From Coq Require Import ZArith Lia.
Module RFPortJointDivSkipMath.
Open Scope Z_scope.
Definition skip dividend_log divisor_log:=Z.min 63(64+divisor_log-dividend_log).
Theorem skip_bounds dividend_log divisor_log:
 0<=dividend_log<=64 ->0<=divisor_log ->
 0<=skip dividend_log divisor_log<=63 /\
 skip dividend_log divisor_log<=64+divisor_log-dividend_log.
Proof.
 intros Dividend Divisor. unfold skip.
 pose proof(Z.le_min_l 63(64+divisor_log-dividend_log)).
 pose proof(Z.le_min_r 63(64+divisor_log-dividend_log)).
 assert(Nonnegative:0<=Z.min 63(64+divisor_log-dividend_log))by(apply Z.min_glb;lia).
 repeat split;lia.
Qed.
Theorem shifted_dividend_bound dividend divisor dividend_log divisor_log:
 0<=dividend ->0<divisor ->
 0<=dividend_log<=64 ->0<=divisor_log ->
 2*dividend<2^(dividend_log+1) ->2^divisor_log<=divisor ->
 2*dividend*2^skip dividend_log divisor_log<2^65*divisor.
Proof.
 intros Nonnegative Positive DividendLog DivisorLog DividendBound DivisorBound.
 destruct(skip_bounds dividend_log divisor_log DividendLog DivisorLog)as[[SkipNonnegative SkipMaximum]SkipBound].
 pose proof(Z.pow_pos_nonneg 2(skip dividend_log divisor_log)ltac:(lia)SkipNonnegative)as FactorPositive.
 assert(ShiftBound:2*dividend*2^skip dividend_log divisor_log<
 2^(dividend_log+1)*2^skip dividend_log divisor_log)by nia.
 rewrite <-Z.pow_add_r in ShiftBound by lia.
 pose proof(Z.pow_le_mono_r 2(dividend_log+1+skip dividend_log divisor_log)(65+divisor_log)ltac:(lia)ltac:(lia))as PowerBound.
 rewrite(Z.pow_add_r 2 65 divisor_log ltac:(lia)DivisorLog)in PowerBound.
 assert(BasePositive:0<2^65)by(apply Z.pow_pos_nonneg;lia).
 nia.
Qed.
Theorem initial_high_bound dividend divisor dividend_log divisor_log:
 0<=dividend ->0<divisor ->
 0<=dividend_log<=64 ->0<=divisor_log ->
 2*dividend<2^(dividend_log+1) ->2^divisor_log<=divisor ->
 0<=(2*dividend*2^skip dividend_log divisor_log)/2^64<2*divisor.
Proof.
 intros Nonnegative Positive DividendLog DivisorLog DividendBound DivisorBound.
 pose proof(shifted_dividend_bound dividend divisor dividend_log divisor_log Nonnegative Positive DividendLog DivisorLog DividendBound DivisorBound)as Bound.
 destruct(skip_bounds dividend_log divisor_log DividendLog DivisorLog)as[[SkipNonnegative SkipMaximum]SkipBound].
 assert(WidthPositive:0<2^64)by(apply Z.pow_pos_nonneg;lia).
 assert(FactorPositive:0<2^skip dividend_log divisor_log)by(apply Z.pow_pos_nonneg;lia).
 split.
 - apply Z.div_pos;nia.
 - apply Z.div_lt_upper_bound;[exact WidthPositive|].
   replace(2^64*(2*divisor))with(2^65*divisor)by ring. exact Bound.
Qed.
Print Assumptions skip_bounds.
Print Assumptions shifted_dividend_bound.
Print Assumptions initial_high_bound.
End RFPortJointDivSkipMath.
