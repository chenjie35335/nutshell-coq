From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceStoreWidthView ReferenceLoadWidthView.
Module ReferenceMemoryWidthByClass.
Definition guard_widths : seq(VarOrder.T*nat) := [::(30795%num,8);(30547%num,16);(30298%num,32);(28098%num,64);(27562%num,32);(26844%num,32);(24549%num,64);(23905%num,64);(32400%num,8);(32041%num,16);(31682%num,32);(31377%num,8);(31021%num,16);(28704%num,32);(28347%num,64);(27790%num,32);(27167%num,32);(24778%num,64);(24204%num,64)].
Definition excluded_other_widths target (store:Store.t) :=
 forall guard width,List.In(guard,width) guard_widths -> width<>target -> is_zero(Store.acc guard store)=true.
Lemma write_range_8 store : excluded_other_widths 8 store ->
 ReferenceStoreWidthView.ReferenceStoreWidthView.value_9119 store=from_nat 7 0 \/
 ReferenceStoreWidthView.ReferenceStoreWidthView.value_9119 store=from_nat 7 8.
Proof.
 intros Excluded.
 have Zero30547:=Excluded 30547%num 16 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero30298:=Excluded 30298%num 32 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero28098:=Excluded 28098%num 64 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero27562:=Excluded 27562%num 32 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero26844:=Excluded 26844%num 32 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero24549:=Excluded 24549%num 64 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero23905:=Excluded 23905%num 64 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 unfold ReferenceStoreWidthView.ReferenceStoreWidthView.value_9119, ReferenceStoreWidthView.ReferenceStoreWidthView.value_10052, ReferenceStoreWidthView.ReferenceStoreWidthView.value_10270, ReferenceStoreWidthView.ReferenceStoreWidthView.value_14543, ReferenceStoreWidthView.ReferenceStoreWidthView.value_14683, ReferenceStoreWidthView.ReferenceStoreWidthView.value_23907, ReferenceStoreWidthView.ReferenceStoreWidthView.value_24550, ReferenceStoreWidthView.ReferenceStoreWidthView.value_26846, ReferenceStoreWidthView.ReferenceStoreWidthView.value_27563, ReferenceStoreWidthView.ReferenceStoreWidthView.value_28100, ReferenceStoreWidthView.ReferenceStoreWidthView.value_28099, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30300, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30299, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30549, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30548, ReferenceStoreWidthView.ReferenceStoreWidthView.value_14682.
 rewrite !Zero30547 !Zero30298 !Zero28098 !Zero27562 !Zero26844 !Zero24549 !Zero23905.
 repeat match goal with |- context[if ?condition then _ else _]=>destruct condition end;
 first [left;reflexivity|right;reflexivity].
Qed.
Lemma write_range_16 store : excluded_other_widths 16 store ->
 ReferenceStoreWidthView.ReferenceStoreWidthView.value_9119 store=from_nat 7 0 \/
 ReferenceStoreWidthView.ReferenceStoreWidthView.value_9119 store=from_nat 7 16.
Proof.
 intros Excluded.
 have Zero30795:=Excluded 30795%num 8 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero30298:=Excluded 30298%num 32 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero28098:=Excluded 28098%num 64 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero27562:=Excluded 27562%num 32 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero26844:=Excluded 26844%num 32 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero24549:=Excluded 24549%num 64 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero23905:=Excluded 23905%num 64 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 unfold ReferenceStoreWidthView.ReferenceStoreWidthView.value_9119, ReferenceStoreWidthView.ReferenceStoreWidthView.value_10052, ReferenceStoreWidthView.ReferenceStoreWidthView.value_10270, ReferenceStoreWidthView.ReferenceStoreWidthView.value_14543, ReferenceStoreWidthView.ReferenceStoreWidthView.value_14683, ReferenceStoreWidthView.ReferenceStoreWidthView.value_23907, ReferenceStoreWidthView.ReferenceStoreWidthView.value_24550, ReferenceStoreWidthView.ReferenceStoreWidthView.value_26846, ReferenceStoreWidthView.ReferenceStoreWidthView.value_27563, ReferenceStoreWidthView.ReferenceStoreWidthView.value_28100, ReferenceStoreWidthView.ReferenceStoreWidthView.value_28099, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30300, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30299, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30549, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30548, ReferenceStoreWidthView.ReferenceStoreWidthView.value_14682.
 rewrite !Zero30795 !Zero30298 !Zero28098 !Zero27562 !Zero26844 !Zero24549 !Zero23905.
 repeat match goal with |- context[if ?condition then _ else _]=>destruct condition end;
 first [left;reflexivity|right;reflexivity].
Qed.
Lemma write_range_32 store : excluded_other_widths 32 store ->
 ReferenceStoreWidthView.ReferenceStoreWidthView.value_9119 store=from_nat 7 0 \/
 ReferenceStoreWidthView.ReferenceStoreWidthView.value_9119 store=from_nat 7 32.
Proof.
 intros Excluded.
 have Zero30795:=Excluded 30795%num 8 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero30547:=Excluded 30547%num 16 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero28098:=Excluded 28098%num 64 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero24549:=Excluded 24549%num 64 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero23905:=Excluded 23905%num 64 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 unfold ReferenceStoreWidthView.ReferenceStoreWidthView.value_9119, ReferenceStoreWidthView.ReferenceStoreWidthView.value_10052, ReferenceStoreWidthView.ReferenceStoreWidthView.value_10270, ReferenceStoreWidthView.ReferenceStoreWidthView.value_14543, ReferenceStoreWidthView.ReferenceStoreWidthView.value_14683, ReferenceStoreWidthView.ReferenceStoreWidthView.value_23907, ReferenceStoreWidthView.ReferenceStoreWidthView.value_24550, ReferenceStoreWidthView.ReferenceStoreWidthView.value_26846, ReferenceStoreWidthView.ReferenceStoreWidthView.value_27563, ReferenceStoreWidthView.ReferenceStoreWidthView.value_28100, ReferenceStoreWidthView.ReferenceStoreWidthView.value_28099, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30300, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30299, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30549, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30548, ReferenceStoreWidthView.ReferenceStoreWidthView.value_14682.
 rewrite !Zero30795 !Zero30547 !Zero28098 !Zero24549 !Zero23905.
 repeat match goal with |- context[if ?condition then _ else _]=>destruct condition end;
 first [left;reflexivity|right;reflexivity].
Qed.
Lemma write_range_64 store : excluded_other_widths 64 store ->
 ReferenceStoreWidthView.ReferenceStoreWidthView.value_9119 store=from_nat 7 0 \/
 ReferenceStoreWidthView.ReferenceStoreWidthView.value_9119 store=from_nat 7 64.
Proof.
 intros Excluded.
 have Zero30795:=Excluded 30795%num 8 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero30547:=Excluded 30547%num 16 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero30298:=Excluded 30298%num 32 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero27562:=Excluded 27562%num 32 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero26844:=Excluded 26844%num 32 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 unfold ReferenceStoreWidthView.ReferenceStoreWidthView.value_9119, ReferenceStoreWidthView.ReferenceStoreWidthView.value_10052, ReferenceStoreWidthView.ReferenceStoreWidthView.value_10270, ReferenceStoreWidthView.ReferenceStoreWidthView.value_14543, ReferenceStoreWidthView.ReferenceStoreWidthView.value_14683, ReferenceStoreWidthView.ReferenceStoreWidthView.value_23907, ReferenceStoreWidthView.ReferenceStoreWidthView.value_24550, ReferenceStoreWidthView.ReferenceStoreWidthView.value_26846, ReferenceStoreWidthView.ReferenceStoreWidthView.value_27563, ReferenceStoreWidthView.ReferenceStoreWidthView.value_28100, ReferenceStoreWidthView.ReferenceStoreWidthView.value_28099, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30300, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30299, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30549, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30548, ReferenceStoreWidthView.ReferenceStoreWidthView.value_14682.
 rewrite !Zero30795 !Zero30547 !Zero30298 !Zero27562 !Zero26844.
 repeat match goal with |- context[if ?condition then _ else _]=>destruct condition end;
 first [left;reflexivity|right;reflexivity].
Qed.
Lemma read_range_8 store : excluded_other_widths 8 store ->
 ReferenceLoadWidthView.ReferenceLoadWidthView.value_9135 store=from_nat 7 0 \/
 ReferenceLoadWidthView.ReferenceLoadWidthView.value_9135 store=from_nat 7 8.
Proof.
 intros Excluded.
 have Zero32041:=Excluded 32041%num 16 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero31682:=Excluded 31682%num 32 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero31021:=Excluded 31021%num 16 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero28704:=Excluded 28704%num 32 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero28347:=Excluded 28347%num 64 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero27790:=Excluded 27790%num 32 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero27167:=Excluded 27167%num 32 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero24778:=Excluded 24778%num 64 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero24204:=Excluded 24204%num 64 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 unfold ReferenceLoadWidthView.ReferenceLoadWidthView.value_9135, ReferenceLoadWidthView.ReferenceLoadWidthView.value_10055, ReferenceLoadWidthView.ReferenceLoadWidthView.value_10273, ReferenceLoadWidthView.ReferenceLoadWidthView.value_14545, ReferenceLoadWidthView.ReferenceLoadWidthView.value_14687, ReferenceLoadWidthView.ReferenceLoadWidthView.value_24267, ReferenceLoadWidthView.ReferenceLoadWidthView.value_24841, ReferenceLoadWidthView.ReferenceLoadWidthView.value_27230, ReferenceLoadWidthView.ReferenceLoadWidthView.value_27853, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28411, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28410, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28768, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28767, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31085, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31084, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31440, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31746, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31745, ReferenceLoadWidthView.ReferenceLoadWidthView.value_32105, ReferenceLoadWidthView.ReferenceLoadWidthView.value_32104, ReferenceLoadWidthView.ReferenceLoadWidthView.value_32463, ReferenceLoadWidthView.ReferenceLoadWidthView.value_14686.
 rewrite !Zero32041 !Zero31682 !Zero31021 !Zero28704 !Zero28347 !Zero27790 !Zero27167 !Zero24778 !Zero24204.
 repeat match goal with |- context[if ?condition then _ else _]=>destruct condition end;
 first [left;reflexivity|right;reflexivity].
Qed.
Lemma read_range_16 store : excluded_other_widths 16 store ->
 ReferenceLoadWidthView.ReferenceLoadWidthView.value_9135 store=from_nat 7 0 \/
 ReferenceLoadWidthView.ReferenceLoadWidthView.value_9135 store=from_nat 7 16.
Proof.
 intros Excluded.
 have Zero32400:=Excluded 32400%num 8 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero31682:=Excluded 31682%num 32 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero31377:=Excluded 31377%num 8 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero28704:=Excluded 28704%num 32 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero28347:=Excluded 28347%num 64 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero27790:=Excluded 27790%num 32 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero27167:=Excluded 27167%num 32 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero24778:=Excluded 24778%num 64 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero24204:=Excluded 24204%num 64 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 unfold ReferenceLoadWidthView.ReferenceLoadWidthView.value_9135, ReferenceLoadWidthView.ReferenceLoadWidthView.value_10055, ReferenceLoadWidthView.ReferenceLoadWidthView.value_10273, ReferenceLoadWidthView.ReferenceLoadWidthView.value_14545, ReferenceLoadWidthView.ReferenceLoadWidthView.value_14687, ReferenceLoadWidthView.ReferenceLoadWidthView.value_24267, ReferenceLoadWidthView.ReferenceLoadWidthView.value_24841, ReferenceLoadWidthView.ReferenceLoadWidthView.value_27230, ReferenceLoadWidthView.ReferenceLoadWidthView.value_27853, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28411, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28410, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28768, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28767, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31085, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31084, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31440, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31746, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31745, ReferenceLoadWidthView.ReferenceLoadWidthView.value_32105, ReferenceLoadWidthView.ReferenceLoadWidthView.value_32104, ReferenceLoadWidthView.ReferenceLoadWidthView.value_32463, ReferenceLoadWidthView.ReferenceLoadWidthView.value_14686.
 rewrite !Zero32400 !Zero31682 !Zero31377 !Zero28704 !Zero28347 !Zero27790 !Zero27167 !Zero24778 !Zero24204.
 repeat match goal with |- context[if ?condition then _ else _]=>destruct condition end;
 first [left;reflexivity|right;reflexivity].
Qed.
Lemma read_range_32 store : excluded_other_widths 32 store ->
 ReferenceLoadWidthView.ReferenceLoadWidthView.value_9135 store=from_nat 7 0 \/
 ReferenceLoadWidthView.ReferenceLoadWidthView.value_9135 store=from_nat 7 32.
Proof.
 intros Excluded.
 have Zero32400:=Excluded 32400%num 8 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero32041:=Excluded 32041%num 16 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero31377:=Excluded 31377%num 8 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero31021:=Excluded 31021%num 16 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero28347:=Excluded 28347%num 64 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero24778:=Excluded 24778%num 64 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero24204:=Excluded 24204%num 64 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 unfold ReferenceLoadWidthView.ReferenceLoadWidthView.value_9135, ReferenceLoadWidthView.ReferenceLoadWidthView.value_10055, ReferenceLoadWidthView.ReferenceLoadWidthView.value_10273, ReferenceLoadWidthView.ReferenceLoadWidthView.value_14545, ReferenceLoadWidthView.ReferenceLoadWidthView.value_14687, ReferenceLoadWidthView.ReferenceLoadWidthView.value_24267, ReferenceLoadWidthView.ReferenceLoadWidthView.value_24841, ReferenceLoadWidthView.ReferenceLoadWidthView.value_27230, ReferenceLoadWidthView.ReferenceLoadWidthView.value_27853, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28411, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28410, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28768, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28767, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31085, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31084, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31440, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31746, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31745, ReferenceLoadWidthView.ReferenceLoadWidthView.value_32105, ReferenceLoadWidthView.ReferenceLoadWidthView.value_32104, ReferenceLoadWidthView.ReferenceLoadWidthView.value_32463, ReferenceLoadWidthView.ReferenceLoadWidthView.value_14686.
 rewrite !Zero32400 !Zero32041 !Zero31377 !Zero31021 !Zero28347 !Zero24778 !Zero24204.
 repeat match goal with |- context[if ?condition then _ else _]=>destruct condition end;
 first [left;reflexivity|right;reflexivity].
Qed.
Lemma read_range_64 store : excluded_other_widths 64 store ->
 ReferenceLoadWidthView.ReferenceLoadWidthView.value_9135 store=from_nat 7 0 \/
 ReferenceLoadWidthView.ReferenceLoadWidthView.value_9135 store=from_nat 7 64.
Proof.
 intros Excluded.
 have Zero32400:=Excluded 32400%num 8 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero32041:=Excluded 32041%num 16 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero31682:=Excluded 31682%num 32 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero31377:=Excluded 31377%num 8 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero31021:=Excluded 31021%num 16 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero28704:=Excluded 28704%num 32 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero27790:=Excluded 27790%num 32 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 have Zero27167:=Excluded 27167%num 32 ltac:(cbn[guard_widths List.In];tauto) ltac:(discriminate).
 unfold ReferenceLoadWidthView.ReferenceLoadWidthView.value_9135, ReferenceLoadWidthView.ReferenceLoadWidthView.value_10055, ReferenceLoadWidthView.ReferenceLoadWidthView.value_10273, ReferenceLoadWidthView.ReferenceLoadWidthView.value_14545, ReferenceLoadWidthView.ReferenceLoadWidthView.value_14687, ReferenceLoadWidthView.ReferenceLoadWidthView.value_24267, ReferenceLoadWidthView.ReferenceLoadWidthView.value_24841, ReferenceLoadWidthView.ReferenceLoadWidthView.value_27230, ReferenceLoadWidthView.ReferenceLoadWidthView.value_27853, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28411, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28410, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28768, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28767, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31085, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31084, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31440, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31746, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31745, ReferenceLoadWidthView.ReferenceLoadWidthView.value_32105, ReferenceLoadWidthView.ReferenceLoadWidthView.value_32104, ReferenceLoadWidthView.ReferenceLoadWidthView.value_32463, ReferenceLoadWidthView.ReferenceLoadWidthView.value_14686.
 rewrite !Zero32400 !Zero32041 !Zero31682 !Zero31377 !Zero31021 !Zero28704 !Zero27790 !Zero27167.
 repeat match goal with |- context[if ?condition then _ else _]=>destruct condition end;
 first [left;reflexivity|right;reflexivity].
Qed.
Theorem widths_range target store : List.In target [::8;16;32;64] -> excluded_other_widths target store ->
 (ReferenceStoreWidthView.ReferenceStoreWidthView.value_9119 store=from_nat 7 0 \/ ReferenceStoreWidthView.ReferenceStoreWidthView.value_9119 store=from_nat 7 target) /\
 (ReferenceLoadWidthView.ReferenceLoadWidthView.value_9135 store=from_nat 7 0 \/ ReferenceLoadWidthView.ReferenceLoadWidthView.value_9135 store=from_nat 7 target).
Proof.
 intros Member Excluded. cbn [List.In] in Member.
 repeat destruct Member as [Equal|Member]; try contradiction; subst target.
 all:split.
 all:first[exact(write_range_8 store Excluded)|exact(write_range_16 store Excluded)|exact(write_range_32 store Excluded)|exact(write_range_64 store Excluded)|exact(read_range_8 store Excluded)|exact(read_range_16 store Excluded)|exact(read_range_32 store Excluded)|exact(read_range_64 store Excluded)].
Qed.
Print Assumptions widths_range.
End ReferenceMemoryWidthByClass.
