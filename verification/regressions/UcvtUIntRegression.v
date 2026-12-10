(* Regression for the corrected firrtl2coq ABI only.  This deliberately fails
   on the recorded pre-fix UInt/sign-extension implementation.  It states
   universal operator laws, not a processor execution counterexample. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
Module UcvtUIntRegression.
Theorem uint_zero_extends width word:
 LoFirrtl.eunop_op Ucvt(Fuint width)word=zext 1 word.
Proof. reflexivity. Qed.
Theorem uint_preserves_value width word:
 to_Z(LoFirrtl.eunop_op Ucvt(Fuint width)word)=to_Zpos word.
Proof.
 rewrite uint_zero_extends. exact(@to_Z_zext word 1 Logic.eq_refl).
Qed.
Theorem sint_identity width word:
 LoFirrtl.eunop_op Ucvt(Fsint width)word=word.
Proof. reflexivity. Qed.
Theorem uint_empty width:
 LoFirrtl.eunop_op Ucvt(Fuint width)[::]=[::false].
Proof. rewrite uint_zero_extends. reflexivity. Qed.
Print Assumptions uint_zero_extends.
Print Assumptions uint_preserves_value.
Print Assumptions sint_identity.
Print Assumptions uint_empty.
End UcvtUIntRegression.
