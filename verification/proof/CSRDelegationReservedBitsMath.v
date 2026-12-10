From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ParameterizedRFTransitionCone.
Module CSRDelegationReservedBitsMath.
Definition reserved_zero (mask word : bits) : Prop :=
 forall index, nth false mask index = false -> nth false word index = false.
Lemma nth_and (left right : bits) index :
 nth false (andB left right) index = (nth false left index && nth false right index).
Proof.
 rewrite /andB /lift0.
 elim: index left right => [|index IH] [|a aa] [|b bb];
 rewrite ?lift_nil_cons ?lift_cons_nil ?lift_cons ?lift_nil /=; try reflexivity;
 try exact (IH _ _).
 all: rewrite IH; by rewrite ?nth_nil ?andFb ?andbF.
Qed.
Lemma nth_or (left right : bits) index :
 nth false (orB left right) index = (nth false left index || nth false right index).
Proof.
 rewrite /orB /lift0.
 elim: index left right => [|index IH] [|a aa] [|b bb];
 rewrite ?lift_nil_cons ?lift_cons_nil ?lift_cons ?lift_nil /=; try reflexivity;
 try exact (IH _ _).
 all: rewrite IH; by rewrite ?nth_nil ?orFb ?orbF.
Qed.
Lemma zero_reserved mask width : reserved_zero mask (nseq width false).
Proof. intros index _. rewrite nth_nseq. by case: (index < width). Qed.
Lemma and_mask_reserved mask word : reserved_zero mask (andB word mask).
Proof. intros index Mask. rewrite nth_and Mask andbF. reflexivity. Qed.
Lemma and_left_reserved mask left right :
 reserved_zero mask left -> reserved_zero mask (andB left right).
Proof. intros Left index Mask. rewrite nth_and (Left index Mask). reflexivity. Qed.
Lemma or_reserved mask left right :
 reserved_zero mask left -> reserved_zero mask right -> reserved_zero mask (orB left right).
Proof. intros Left Right index Mask. rewrite nth_or (Left index Mask) (Right index Mask). reflexivity. Qed.
Lemma zext_reserved mask word padding :
 reserved_zero mask word -> reserved_zero mask (zext padding word).
Proof.
 intros Value index Mask. rewrite /zext nth_cat.
 case: (index < size word); first exact (Value index Mask).
 rewrite nth_nseq. by case: (index - size word < padding).
Qed.
Lemma low_reserved mask word width :
 reserved_zero mask word -> reserved_zero mask (low width word).
Proof.
 intros Value index Mask. rewrite /low nth_cat.
 case Bounds: (index < size (take width word)).
 - have Bound : index < width.
   { rewrite size_take_min leq_min in Bounds. exact (proj1 (andP Bounds)). }
   rewrite (@nth_take width bool false index Bound word). exact (Value index Mask).
 - rewrite nth_nseq. by case: (index - size (take width word) < width - size word).
Qed.
Lemma fit_reserved mask word width :
 reserved_zero mask word -> reserved_zero mask (LoCircuit.LoCircuit.fit (Fuint width) word).
Proof. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. exact (low_reserved mask word width). Qed.
Lemma self_reserved mask : reserved_zero mask mask.
Proof. intros index Mask. exact Mask. Qed.
Lemma and_right_reserved mask left right :
 reserved_zero mask right -> reserved_zero mask (andB left right).
Proof. intros Right index Mask. rewrite nth_and (Right index Mask) andbF. reflexivity. Qed.
Lemma uint_and_left mask left right width1 width2 :
 reserved_zero mask left -> reserved_zero mask (LoFirrtl.ebinop_op Band (Fuint width1) (Fuint width2) left right).
Proof. intros Left. cbn [LoFirrtl.ebinop_op]. apply and_left_reserved. apply zext_reserved. exact Left. Qed.
Lemma uint_and_right mask left right width1 width2 :
 reserved_zero mask right -> reserved_zero mask (LoFirrtl.ebinop_op Band (Fuint width1) (Fuint width2) left right).
Proof. intros Right. cbn [LoFirrtl.ebinop_op]. apply and_right_reserved. apply zext_reserved. exact Right. Qed.
Lemma uint_or mask left right width1 width2 :
 reserved_zero mask left -> reserved_zero mask right -> reserved_zero mask (LoFirrtl.ebinop_op Bor (Fuint width1) (Fuint width2) left right).
Proof. intros Left Right. cbn [LoFirrtl.ebinop_op]. apply or_reserved; apply zext_reserved; assumption. Qed.
Lemma uint_mux mask condition left right store types width1 width2 :
 LoFirrtl.type_of_fexpr left types=Fuint width1 ->
 LoFirrtl.type_of_fexpr right types=Fuint width2 ->
 reserved_zero mask (LoCircuit.LoCircuit.value left store types) ->
 reserved_zero mask (LoCircuit.LoCircuit.value right store types) ->
 reserved_zero mask (LoCircuit.LoCircuit.value (@Emux _ condition left right) store types).
Proof.
 intros LeftType RightType Left Right.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux LeftType RightType.
 case: (~~is_zero(LoCircuit.LoCircuit.value condition store types)); apply zext_reserved; assumption.
Qed.
Definition medeleg_mask : bits := from_Z 16 (48127%Z).
Definition mideleg_mask : bits := from_Z 10 (546%Z).
Print Assumptions fit_reserved.
Print Assumptions or_reserved.
End CSRDelegationReservedBitsMath.
