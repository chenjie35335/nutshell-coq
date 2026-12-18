From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.
From nbits Require Import NBits.
Module XbarTags.
Inductive client := CPU | IWalk | DWalk | Other.
Definition word c := match c with CPU=>[::false;false]|IWalk=>[::true;false]|DWalk=>[::false;true]|Other=>[::true;true] end.
Definition response_id c : VarOrder.T := BinNat.N.of_nat (match c with CPU=>7240|IWalk=>7238|DWalk=>7236|Other=>7234 end)%nat.
Definition matches c a b := match c with CPU=>negb a && negb b|IWalk=>a && negb b|DWalk=>negb a && b|Other=>a && b end.
Lemma selected c response a b : [::true]=[::response && matches c a b] -> [::a;b]=word c /\ response=true.
Proof. destruct c,response,a,b; vm_compute; intros H; try discriminate; auto. Qed.
End XbarTags.
