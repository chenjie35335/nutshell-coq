From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceMemoryForwardValidCore ReferenceMemoryForwardValidAlignment.
Module ReferenceMemoryForwardValidAddress.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module C:=ReferenceMemoryForwardValidCore.ReferenceMemoryForwardValidCore.
Module A:=ReferenceMemoryForwardValidAlignment.ReferenceMemoryForwardValidAlignment.
Definition address_alignment (flag:VarOrder.T) store : Prop :=
 flag = 32486%num \/
 (flag = 32143%num /\ extract 0 0(Store.acc 38405%num store)=zeros 1) \/
 (flag = 31784%num /\ extract 1 0(Store.acc 38596%num store)=zeros 2) \/
 (flag = 31123%num /\ extract 0 0(Store.acc 38964%num store)=zeros 1) \/
 (flag = 28806%num /\ extract 1 0(Store.acc 39155%num store)=zeros 2) \/
 (flag = 28449%num /\ extract 2 0(Store.acc 39346%num store)=zeros 3) \/
 (flag = 30587%num /\ extract 0 0(Store.acc 36890%num store)=zeros 1) \/
 (flag = 30338%num /\ extract 1 0(Store.acc 37081%num store)=zeros 2) \/
 (flag = 28138%num /\ extract 2 0(Store.acc 37272%num store)=zeros 3).
Definition required_alignment required store := match required with None=>True |Some flag=>address_alignment flag store end.
Section Edge.
Context {choices phase previous inputs states} (view:V.edge_view choices phase previous inputs states).
Let store:=L.lane_store view.
Lemma aligned_flag flag : address_alignment flag store -> is_zero(Store.acc flag store)=false.
Proof.
 unfold address_alignment. move=> Cases.
 destruct Cases as [Equal|[Case|[Case|[Case|[Case|[Case|[Case|[Case|Case]]]]]]]].
 - subst flag. rewrite (A.aligned_32486 view). reflexivity.
 - destruct Case as [Equal Aligned]. subst flag. rewrite (A.aligned_32143 view Aligned). reflexivity.
 - destruct Case as [Equal Aligned]. subst flag. rewrite (A.aligned_31784 view Aligned). reflexivity.
 - destruct Case as [Equal Aligned]. subst flag. rewrite (A.aligned_31123 view Aligned). reflexivity.
 - destruct Case as [Equal Aligned]. subst flag. rewrite (A.aligned_28806 view Aligned). reflexivity.
 - destruct Case as [Equal Aligned]. subst flag. rewrite (A.aligned_28449 view Aligned). reflexivity.
 - destruct Case as [Equal Aligned]. subst flag. rewrite (A.aligned_30587 view Aligned). reflexivity.
 - destruct Case as [Equal Aligned]. subst flag. rewrite (A.aligned_30338 view Aligned). reflexivity.
 - destruct Case as [Equal Aligned]. subst flag. rewrite (A.aligned_28138 view Aligned). reflexivity.
Qed.
Theorem actual_valid_from_class write guard required :
 List.In (guard,required) (C.rows write) ->
 is_zero(Store.acc 9772%num store)=false -> is_zero(Store.acc guard store)=false ->
 required_alignment required store -> is_zero(Store.acc(C.valid_id write) store)=false.
Proof.
 move=> Row Checker Guard Aligned.
 apply (C.actual_valid_from_class view write guard required Row Checker Guard).
 destruct required as [flag|]; last exact I.
 exact (aligned_flag flag Aligned).
Qed.
End Edge.
Print Assumptions actual_valid_from_class.
End ReferenceMemoryForwardValidAddress.
