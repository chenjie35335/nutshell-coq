From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require UIntForwardingFacts.
Module UIntHeadZero.
Lemma head_fit typ word : head false word=false -> head false(LoCircuit.LoCircuit.fit typ word)=false.
Proof.
 destruct word as[|b rest];intro Head;[|cbn in Head;subst b].
 - destruct typ;cbn[LoCircuit.LoCircuit.fit sizeof_fgtyp zext sext msb splitmsb zeros copy];try reflexivity;destruct n;reflexivity.
 - destruct typ;cbn[LoCircuit.LoCircuit.fit sizeof_fgtyp zext sext];try reflexivity;destruct n;reflexivity.
Qed.
Lemma left_zero_and right_type right : head false(LoFirrtl.ebinop_op Band(Fuint 1)right_type[::false]right)=false.
Proof. destruct right_type;try reflexivity.
 cbn[LoFirrtl.ebinop_op]. rewrite UIntForwardingFacts.UIntForwardingFacts.head_andB. reflexivity.
Qed.
Print Assumptions left_zero_and.
End UIntHeadZero.
