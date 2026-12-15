From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
Module UIntRuntimeNormalization.


Lemma fit_bit bit : firrtl.LoCircuit.LoCircuit.fit (Fuint 1) [::bit]=[::bit].
Proof. reflexivity. Qed.
Lemma uint_equal width left right : size left=width -> size right=width ->
 firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (Fuint width) (Fuint width) left right=[::left==right].
Proof.
 move=> Wleft Wright. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op firrtl.Firrtl_with_implicit_widths.LoFirrtl.binop_bcmp].
 by rewrite Wleft Wright maxnn subnn !zext0.
Qed.
Lemma below_machine word : size word= 2 ->
 firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Blt) (Fuint 2) (Fuint 2) word [::true;true]=[::word!=[::true;true]].
Proof.
 move=> Width. destruct word as [|a [|b [|c rest]]]; cbn [size] in Width; try discriminate.
 by destruct a,b; vm_compute.
Qed.
Lemma fit_at_two word : size word= 2 -> firrtl.LoCircuit.LoCircuit.fit (Fuint 2) word=word.
Proof.
 move=> Width. destruct word as [|a [|b [|c rest]]]; cbn [size] in Width; try discriminate.
 reflexivity.
Qed.
Print Assumptions uint_equal.
Print Assumptions below_machine.
End UIntRuntimeNormalization.
