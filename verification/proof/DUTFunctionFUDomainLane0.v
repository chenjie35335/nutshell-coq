From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTFunctionPriorityLane0 DUTFUPriorityLane0.
Module DUTFunctionFUDomainLane0.
Definition atomic_guards : seq VarOrder.T := [::50871%num;50873%num;50875%num;50877%num;50879%num;50881%num;50883%num;50885%num;50887%num;50889%num;50891%num;50893%num;50895%num].
Definition atomic_disabled (store:Store.t) := forall guard, List.In guard atomic_guards -> is_zero(Store.acc guard store)=true.
Lemma pair_50906_51031 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51031 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50906 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51031, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50906.
 destruct (is_zero(Store.acc (50908%num) store)).
 - intro Match. discriminate Match.
 - intro Match. discriminate Match.
Qed.
Lemma pair_50904_51030 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51030 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50904 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51030, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50904.
 destruct (is_zero(Store.acc (50907%num) store)).
 - intro Match. exact(pair_50906_51031 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50902_51029 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51029 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50902 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51029, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50902.
 destruct (is_zero(Store.acc (50905%num) store)).
 - intro Match. exact(pair_50904_51030 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50900_51028 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51028 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50900 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51028, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50900.
 destruct (is_zero(Store.acc (50903%num) store)).
 - intro Match. exact(pair_50902_51029 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50898_51027 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51027 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50898 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51027, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50898.
 destruct (is_zero(Store.acc (50901%num) store)).
 - intro Match. exact(pair_50900_51028 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50896_51026 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51026 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50896 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51026, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50896.
 destruct (is_zero(Store.acc (50899%num) store)).
 - intro Match. exact(pair_50898_51027 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50894_51025 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51025 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50894 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51025, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50894.
 destruct (is_zero(Store.acc (50897%num) store)).
 - intro Match. exact(pair_50896_51026 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50892_51024 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51024 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50892 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51024, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50892.
 rewrite (Disabled (50895%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_50894_51025 store Disabled Match).
Qed.
Lemma pair_50890_51023 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51023 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50890 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51023, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50890.
 rewrite (Disabled (50893%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_50892_51024 store Disabled Match).
Qed.
Lemma pair_50888_51022 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51022 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50888 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51022, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50888.
 rewrite (Disabled (50891%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_50890_51023 store Disabled Match).
Qed.
Lemma pair_50886_51021 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51021 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50886 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51021, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50886.
 rewrite (Disabled (50889%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_50888_51022 store Disabled Match).
Qed.
Lemma pair_50884_51020 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51020 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50884 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51020, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50884.
 rewrite (Disabled (50887%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_50886_51021 store Disabled Match).
Qed.
Lemma pair_50882_51019 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51019 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50882 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51019, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50882.
 rewrite (Disabled (50885%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_50884_51020 store Disabled Match).
Qed.
Lemma pair_50880_51018 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51018 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50880 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51018, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50880.
 rewrite (Disabled (50883%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_50882_51019 store Disabled Match).
Qed.
Lemma pair_50878_51017 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51017 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50878 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51017, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50878.
 rewrite (Disabled (50881%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_50880_51018 store Disabled Match).
Qed.
Lemma pair_50876_51016 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51016 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50876 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51016, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50876.
 rewrite (Disabled (50879%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_50878_51017 store Disabled Match).
Qed.
Lemma pair_50874_51015 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51015 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50874 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51015, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50874.
 rewrite (Disabled (50877%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_50876_51016 store Disabled Match).
Qed.
Lemma pair_50872_51014 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51014 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50872 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51014, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50872.
 rewrite (Disabled (50875%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_50874_51015 store Disabled Match).
Qed.
Lemma pair_50870_51013 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51013 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50870 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51013, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50870.
 rewrite (Disabled (50873%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_50872_51014 store Disabled Match).
Qed.
Lemma pair_50868_51012 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51012 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50868 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51012, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50868.
 rewrite (Disabled (50871%num) ltac:(cbn [atomic_guards List.In];tauto)).
 intro Match. exact(pair_50870_51013 store Disabled Match).
Qed.
Lemma pair_50866_51011 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51011 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50866 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51011, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50866.
 destruct (is_zero(Store.acc (50869%num) store)).
 - intro Match. exact(pair_50868_51012 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50864_51010 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51010 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50864 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51010, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50864.
 destruct (is_zero(Store.acc (50867%num) store)).
 - intro Match. exact(pair_50866_51011 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50862_51009 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51009 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50862 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51009, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50862.
 destruct (is_zero(Store.acc (50865%num) store)).
 - intro Match. exact(pair_50864_51010 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50860_51008 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51008 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50860 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51008, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50860.
 destruct (is_zero(Store.acc (50863%num) store)).
 - intro Match. exact(pair_50862_51009 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50858_51007 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51007 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50858 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51007, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50858.
 destruct (is_zero(Store.acc (50861%num) store)).
 - intro Match. exact(pair_50860_51008 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50856_51006 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51006 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50856 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51006, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50856.
 destruct (is_zero(Store.acc (50859%num) store)).
 - intro Match. exact(pair_50858_51007 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50854_51005 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51005 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50854 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51005, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50854.
 destruct (is_zero(Store.acc (50857%num) store)).
 - intro Match. exact(pair_50856_51006 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50852_51004 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51004 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50852 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51004, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50852.
 destruct (is_zero(Store.acc (50855%num) store)).
 - intro Match. exact(pair_50854_51005 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_50850_51003 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51003 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50850 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51003, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50850.
 destruct (is_zero(Store.acc (50853%num) store)).
 - intro Match. exact(pair_50852_51004 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_50848_51002 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51002 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50848 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51002, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50848.
 destruct (is_zero(Store.acc (50851%num) store)).
 - intro Match. exact(pair_50850_51003 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50846_51001 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51001 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50846 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51001, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50846.
 destruct (is_zero(Store.acc (50849%num) store)).
 - intro Match. exact(pair_50848_51002 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50844_51000 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_51000 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50844 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_51000, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50844.
 destruct (is_zero(Store.acc (50847%num) store)).
 - intro Match. exact(pair_50846_51001 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50842_50999 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50999 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50842 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50999, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50842.
 destruct (is_zero(Store.acc (50845%num) store)).
 - intro Match. exact(pair_50844_51000 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50840_50998 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50998 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50840 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50998, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50840.
 destruct (is_zero(Store.acc (50843%num) store)).
 - intro Match. exact(pair_50842_50999 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50838_50997 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50997 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50838 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50997, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50838.
 destruct (is_zero(Store.acc (50841%num) store)).
 - intro Match. exact(pair_50840_50998 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_50836_50996 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50996 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50836 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50996, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50836.
 destruct (is_zero(Store.acc (50839%num) store)).
 - intro Match. exact(pair_50838_50997 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_50834_50995 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50995 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50834 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50995, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50834.
 destruct (is_zero(Store.acc (50837%num) store)).
 - intro Match. exact(pair_50836_50996 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50832_50994 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50994 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50832 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50994, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50832.
 destruct (is_zero(Store.acc (50835%num) store)).
 - intro Match. exact(pair_50834_50995 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50830_50993 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50993 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50830 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50993, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50830.
 destruct (is_zero(Store.acc (50833%num) store)).
 - intro Match. exact(pair_50832_50994 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50828_50992 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50992 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50828 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50992, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50828.
 destruct (is_zero(Store.acc (50831%num) store)).
 - intro Match. exact(pair_50830_50993 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50826_50991 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50991 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50826 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50991, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50826.
 destruct (is_zero(Store.acc (50829%num) store)).
 - intro Match. exact(pair_50828_50992 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50824_50990 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50990 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50824 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50990, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50824.
 destruct (is_zero(Store.acc (50827%num) store)).
 - intro Match. exact(pair_50826_50991 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50822_50989 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50989 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50822 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50989, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50822.
 destruct (is_zero(Store.acc (50825%num) store)).
 - intro Match. exact(pair_50824_50990 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50820_50988 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50988 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50820 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50988, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50820.
 destruct (is_zero(Store.acc (50823%num) store)).
 - intro Match. exact(pair_50822_50989 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50818_50987 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50987 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50818 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50987, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50818.
 destruct (is_zero(Store.acc (50821%num) store)).
 - intro Match. exact(pair_50820_50988 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50816_50986 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50986 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50816 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50986, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50816.
 destruct (is_zero(Store.acc (50819%num) store)).
 - intro Match. exact(pair_50818_50987 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50814_50985 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50985 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50814 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50985, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50814.
 destruct (is_zero(Store.acc (50817%num) store)).
 - intro Match. exact(pair_50816_50986 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50812_50984 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50984 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50812 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50984, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50812.
 destruct (is_zero(Store.acc (50815%num) store)).
 - intro Match. exact(pair_50814_50985 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50810_50983 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50983 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50810 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50983, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50810.
 destruct (is_zero(Store.acc (50813%num) store)).
 - intro Match. exact(pair_50812_50984 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50808_50982 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50982 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50808 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50982, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50808.
 destruct (is_zero(Store.acc (50811%num) store)).
 - intro Match. exact(pair_50810_50983 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50806_50981 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50981 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50806 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50981, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50806.
 destruct (is_zero(Store.acc (50809%num) store)).
 - intro Match. exact(pair_50808_50982 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50804_50980 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50980 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50804 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50980, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50804.
 destruct (is_zero(Store.acc (50807%num) store)).
 - intro Match. exact(pair_50806_50981 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50802_50979 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50979 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50802 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50979, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50802.
 destruct (is_zero(Store.acc (50805%num) store)).
 - intro Match. exact(pair_50804_50980 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50800_50978 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50978 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50800 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50978, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50800.
 destruct (is_zero(Store.acc (50803%num) store)).
 - intro Match. exact(pair_50802_50979 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50798_50977 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50977 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50798 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50977, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50798.
 destruct (is_zero(Store.acc (50801%num) store)).
 - intro Match. exact(pair_50800_50978 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50796_50976 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50976 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50796 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50976, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50796.
 destruct (is_zero(Store.acc (50799%num) store)).
 - intro Match. exact(pair_50798_50977 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_50794_50975 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50975 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50794 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50975, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50794.
 destruct (is_zero(Store.acc (50797%num) store)).
 - intro Match. exact(pair_50796_50976 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_50792_50974 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50974 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50792 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50974, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50792.
 destruct (is_zero(Store.acc (50795%num) store)).
 - intro Match. exact(pair_50794_50975 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_50790_50973 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50973 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50790 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50973, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50790.
 destruct (is_zero(Store.acc (50793%num) store)).
 - intro Match. exact(pair_50792_50974 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_50788_50972 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50972 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50788 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50972, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50788.
 destruct (is_zero(Store.acc (50791%num) store)).
 - intro Match. exact(pair_50790_50973 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50786_50971 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50971 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50786 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50971, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50786.
 destruct (is_zero(Store.acc (50789%num) store)).
 - intro Match. exact(pair_50788_50972 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50784_50970 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50970 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50784 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50970, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50784.
 destruct (is_zero(Store.acc (50787%num) store)).
 - intro Match. exact(pair_50786_50971 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50782_50969 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50969 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50782 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50969, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50782.
 destruct (is_zero(Store.acc (50785%num) store)).
 - intro Match. exact(pair_50784_50970 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50780_50968 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50968 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50780 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50968, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50780.
 destruct (is_zero(Store.acc (50783%num) store)).
 - intro Match. exact(pair_50782_50969 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50778_50967 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50967 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50778 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50967, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50778.
 destruct (is_zero(Store.acc (50781%num) store)).
 - intro Match. exact(pair_50780_50968 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50776_50966 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50966 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50776 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50966, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50776.
 destruct (is_zero(Store.acc (50779%num) store)).
 - intro Match. exact(pair_50778_50967 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50774_50965 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50965 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50774 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50965, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50774.
 destruct (is_zero(Store.acc (50777%num) store)).
 - intro Match. exact(pair_50776_50966 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50772_50964 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50964 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50772 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50964, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50772.
 destruct (is_zero(Store.acc (50775%num) store)).
 - intro Match. exact(pair_50774_50965 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50770_50963 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50963 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50770 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50963, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50770.
 destruct (is_zero(Store.acc (50773%num) store)).
 - intro Match. exact(pair_50772_50964 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50768_50962 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50962 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50768 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50962, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50768.
 destruct (is_zero(Store.acc (50771%num) store)).
 - intro Match. exact(pair_50770_50963 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50766_50961 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50961 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50766 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50961, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50766.
 destruct (is_zero(Store.acc (50769%num) store)).
 - intro Match. exact(pair_50768_50962 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50764_50960 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50960 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50764 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50960, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50764.
 destruct (is_zero(Store.acc (50767%num) store)).
 - intro Match. exact(pair_50766_50961 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50762_50959 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50959 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50762 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50959, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50762.
 destruct (is_zero(Store.acc (50765%num) store)).
 - intro Match. exact(pair_50764_50960 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50760_50958 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50958 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50760 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50958, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50760.
 destruct (is_zero(Store.acc (50763%num) store)).
 - intro Match. exact(pair_50762_50959 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50758_50957 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50957 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50758 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50957, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50758.
 destruct (is_zero(Store.acc (50761%num) store)).
 - intro Match. exact(pair_50760_50958 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50756_50956 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50956 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50756 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50956, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50756.
 destruct (is_zero(Store.acc (50759%num) store)).
 - intro Match. exact(pair_50758_50957 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_50754_50955 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50955 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50754 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50955, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50754.
 destruct (is_zero(Store.acc (50757%num) store)).
 - intro Match. exact(pair_50756_50956 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_50752_50954 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50954 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50752 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50954, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50752.
 destruct (is_zero(Store.acc (50755%num) store)).
 - intro Match. exact(pair_50754_50955 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_50750_50953 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50953 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50750 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50953, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50750.
 destruct (is_zero(Store.acc (50753%num) store)).
 - intro Match. exact(pair_50752_50954 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50748_50952 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50952 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50748 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50952, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50748.
 destruct (is_zero(Store.acc (50751%num) store)).
 - intro Match. exact(pair_50750_50953 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50746_50951 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50951 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50746 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50951, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50746.
 destruct (is_zero(Store.acc (50749%num) store)).
 - intro Match. exact(pair_50748_50952 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50744_50950 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50950 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50744 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50950, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50744.
 destruct (is_zero(Store.acc (50747%num) store)).
 - intro Match. exact(pair_50746_50951 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50742_50949 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50949 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50742 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50949, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50742.
 destruct (is_zero(Store.acc (50745%num) store)).
 - intro Match. exact(pair_50744_50950 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50740_50948 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50948 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50740 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50948, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50740.
 destruct (is_zero(Store.acc (50743%num) store)).
 - intro Match. exact(pair_50742_50949 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50738_50947 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50947 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50738 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50947, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50738.
 destruct (is_zero(Store.acc (50741%num) store)).
 - intro Match. exact(pair_50740_50948 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50736_50946 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50946 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50736 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50946, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50736.
 destruct (is_zero(Store.acc (50739%num) store)).
 - intro Match. exact(pair_50738_50947 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50734_50945 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50945 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50734 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50945, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50734.
 destruct (is_zero(Store.acc (50737%num) store)).
 - intro Match. exact(pair_50736_50946 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50732_50944 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50944 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50732 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50944, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50732.
 destruct (is_zero(Store.acc (50735%num) store)).
 - intro Match. exact(pair_50734_50945 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_50730_50943 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50943 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50730 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50943, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50730.
 destruct (is_zero(Store.acc (50733%num) store)).
 - intro Match. exact(pair_50732_50944 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_50728_50942 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50942 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50728 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50942, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50728.
 destruct (is_zero(Store.acc (50731%num) store)).
 - intro Match. exact(pair_50730_50943 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_50726_50941 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50941 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50726 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50941, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50726.
 destruct (is_zero(Store.acc (50729%num) store)).
 - intro Match. exact(pair_50728_50942 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_50724_50940 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50940 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50724 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50940, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50724.
 destruct (is_zero(Store.acc (50727%num) store)).
 - intro Match. exact(pair_50726_50941 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_50722_50939 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50939 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50722 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50939, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50722.
 destruct (is_zero(Store.acc (50725%num) store)).
 - intro Match. exact(pair_50724_50940 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_50720_50938 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50938 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50720 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50938, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50720.
 destruct (is_zero(Store.acc (50723%num) store)).
 - intro Match. exact(pair_50722_50939 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_50718_50937 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50937 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50718 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50937, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50718.
 destruct (is_zero(Store.acc (50721%num) store)).
 - intro Match. exact(pair_50720_50938 store Disabled Match).
 - intro Match. reflexivity.
Qed.
Lemma pair_50716_50936 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50936 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50716 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50936, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50716.
 destruct (is_zero(Store.acc (50719%num) store)).
 - intro Match. exact(pair_50718_50937 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50714_50935 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50935 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50714 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50935, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50714.
 destruct (is_zero(Store.acc (50717%num) store)).
 - intro Match. exact(pair_50716_50936 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50712_50934 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50934 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50712 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50934, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50712.
 destruct (is_zero(Store.acc (50715%num) store)).
 - intro Match. exact(pair_50714_50935 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50710_50933 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50933 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50710 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50933, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50710.
 destruct (is_zero(Store.acc (50713%num) store)).
 - intro Match. exact(pair_50712_50934 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50708_50932 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50932 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50708 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50932, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50708.
 destruct (is_zero(Store.acc (50711%num) store)).
 - intro Match. exact(pair_50710_50933 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50706_50931 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50931 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50706 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50931, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50706.
 destruct (is_zero(Store.acc (50709%num) store)).
 - intro Match. exact(pair_50708_50932 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50704_50930 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50930 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50704 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50930, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50704.
 destruct (is_zero(Store.acc (50707%num) store)).
 - intro Match. exact(pair_50706_50931 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50702_50929 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50929 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50702 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50929, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50702.
 destruct (is_zero(Store.acc (50705%num) store)).
 - intro Match. exact(pair_50704_50930 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50700_50928 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50928 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50700 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50928, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50700.
 destruct (is_zero(Store.acc (50703%num) store)).
 - intro Match. exact(pair_50702_50929 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50698_50927 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50927 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50698 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50927, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50698.
 destruct (is_zero(Store.acc (50701%num) store)).
 - intro Match. exact(pair_50700_50928 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50696_50926 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50926 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50696 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50926, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50696.
 destruct (is_zero(Store.acc (50699%num) store)).
 - intro Match. exact(pair_50698_50927 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50694_50925 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50925 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50694 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50925, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50694.
 destruct (is_zero(Store.acc (50697%num) store)).
 - intro Match. exact(pair_50696_50926 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50692_50924 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50924 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50692 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50924, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50692.
 destruct (is_zero(Store.acc (50695%num) store)).
 - intro Match. exact(pair_50694_50925 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50690_50923 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50923 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50690 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50923, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50690.
 destruct (is_zero(Store.acc (50693%num) store)).
 - intro Match. exact(pair_50692_50924 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50688_50922 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50922 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50688 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50922, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50688.
 destruct (is_zero(Store.acc (50691%num) store)).
 - intro Match. exact(pair_50690_50923 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50686_50921 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50921 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50686 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50921, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50686.
 destruct (is_zero(Store.acc (50689%num) store)).
 - intro Match. exact(pair_50688_50922 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50684_50920 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50920 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50684 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50920, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50684.
 destruct (is_zero(Store.acc (50687%num) store)).
 - intro Match. exact(pair_50686_50921 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50682_50919 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50919 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50682 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50919, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50682.
 destruct (is_zero(Store.acc (50685%num) store)).
 - intro Match. exact(pair_50684_50920 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50680_50918 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50918 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50680 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50918, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50680.
 destruct (is_zero(Store.acc (50683%num) store)).
 - intro Match. exact(pair_50682_50919 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50678_50917 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50917 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50678 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50917, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50678.
 destruct (is_zero(Store.acc (50681%num) store)).
 - intro Match. exact(pair_50680_50918 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50676_50916 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50916 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50676 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50916, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50676.
 destruct (is_zero(Store.acc (50679%num) store)).
 - intro Match. exact(pair_50678_50917 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50674_50915 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50915 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50674 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50915, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50674.
 destruct (is_zero(Store.acc (50677%num) store)).
 - intro Match. exact(pair_50676_50916 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50672_50914 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50914 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50672 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50914, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50672.
 destruct (is_zero(Store.acc (50675%num) store)).
 - intro Match. exact(pair_50674_50915 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50670_50913 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50913 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50670 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50913, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50670.
 destruct (is_zero(Store.acc (50673%num) store)).
 - intro Match. exact(pair_50672_50914 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50668_50912 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50912 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50668 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50912, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50668.
 destruct (is_zero(Store.acc (50671%num) store)).
 - intro Match. exact(pair_50670_50913 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50666_50911 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50911 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50666 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50911, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50666.
 destruct (is_zero(Store.acc (50669%num) store)).
 - intro Match. exact(pair_50668_50912 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50664_50910 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50910 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50664 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50910, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50664.
 destruct (is_zero(Store.acc (50667%num) store)).
 - intro Match. exact(pair_50666_50911 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50662_50909 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50909 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50662 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50909, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50662.
 destruct (is_zero(Store.acc (50665%num) store)).
 - intro Match. exact(pair_50664_50910 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma pair_50652_50655 store : atomic_disabled store -> DUTFUPriorityLane0.DUTFUPriorityLane0.value_50655 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50652 store) 5=false.
Proof.
 intros Disabled. unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_50655, DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50652.
 destruct (is_zero(Store.acc (50663%num) store)).
 - intro Match. exact(pair_50662_50909 store Disabled Match).
 - intro Match. discriminate Match.
Qed.
Lemma override_49992 store : nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49952 store) 5=false -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49992 store) 5=false.
Proof.
 intro Raw. unfold DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49992. destruct (is_zero(Store.acc (50004%num) store)).
 - exact Raw.
 - reflexivity.
Qed.
Lemma override_49995 store : nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49952 store) 5=false -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49995 store) 5=false.
Proof.
 intro Raw. unfold DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49995. destruct (is_zero(Store.acc (50000%num) store)).
 - exact(override_49992 store Raw).
 - reflexivity.
Qed.
Lemma override_49993 store : nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49952 store) 5=false -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49993 store) 5=false.
Proof.
 intro Raw. unfold DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49993. destruct (is_zero(Store.acc (49996%num) store)).
 - exact(override_49995 store Raw).
 - reflexivity.
Qed.
Lemma override_49990 store : nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49952 store) 5=false -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49990 store) 5=false.
Proof.
 intro Raw. unfold DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49990. destruct (is_zero(Store.acc (49994%num) store)).
 - exact(override_49992 store Raw).
 - exact(override_49993 store Raw).
Qed.
Lemma override_49908 store : nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49952 store) 5=false -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49908 store) 5=false.
Proof.
 intro Raw. unfold DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49908. destruct (is_zero(Store.acc (49991%num) store)).
 - exact Raw.
 - exact(override_49990 store Raw).
Qed.
Theorem lsu_function_bit5 store : atomic_disabled store ->
 DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 store=from_nat 3 1 -> nth false (DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49908 store) 5=false.
Proof.
 intros Disabled FU. apply override_49908.
 unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 in FU.
 destruct (is_zero(Store.acc (50656%num) store)); last discriminate FU.
 unfold DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49952. destruct (is_zero(Store.acc (50653%num) store)).
 - exact(pair_50652_50655 store Disabled FU).
 - reflexivity.
Qed.
Print Assumptions lsu_function_bit5.
End DUTFunctionFUDomainLane0.
