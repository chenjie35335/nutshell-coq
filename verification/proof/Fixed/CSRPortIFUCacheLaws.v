From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutFixed Require Import CSRPortIFUCacheStateCone.
Module CSRPortIFUCacheLaws.
Import CSRPortIFUCacheStateCone.CSRPortIFUCacheStateCone.
Definition busy (state:bits):= ~~is_zero state.
Definition valid (state:bits) (flush:bool):=busy state && ~~flush.
Lemma bits3 (a b c:bool):busy [::a;b;c]= (a || b || c).
Proof. by destruct a,b,c. Qed.
Lemma change_busy accept mmio mr mp ir ip release a b c:
 busy (LoCircuit.fit (Fuint 3) (from_nat 3 (next accept mmio mr mp ir ip release a b c)))=
 (if a || b || c then ~~(a && ~~b && c && release) else accept).
Proof.
 destruct a,b,c;cbn [next negb andb orb];try reflexivity;
 try by case:mr;
 try by case:mp;
 try by case:ir;
 try by case:ip;
 try by case:release.
 by destruct accept,mmio.
Qed.
Definition update (busy reply flush seen take clear ready:bool):=
 let status:=reply && ~~flush in
 let send:=(ready || clear) && status in
 let release:=send || flush || seen in
 let occupied:= if busy then ~~(reply && release) else take && ~~clear in
 let next_flush:=busy && (clear || flush) in
 let next_seen:=busy && (seen || send) in
 let enqueue:=ready && (status && ~~clear) in
 (occupied && next_seen=false) /\
 (occupied && ~~next_flush=(~~clear && (take || (busy && ~~flush && ~~enqueue)))) /\
 (enqueue=true -> busy && ~~flush=true) /\
 (take=true -> busy=false).
Lemma transition (b reply flush seen take clear ready:bool):
 (reply=true -> b=true) -> (take=true -> b=false) -> b && seen=false ->
 update b reply flush seen take clear ready.
Proof.
 unfold update.
 destruct b,reply,seen,take;try (move=> A B C;discriminate C);
 try (move=> A B C;discriminate (A Logic.eq_refl));
 try (move=> A B C;discriminate (B Logic.eq_refl));
 destruct flush,clear,ready;cbn [andb negb orb];intros;repeat split;try reflexivity;try discriminate.
Qed.
Print Assumptions change_busy.
Print Assumptions transition.
End CSRPortIFUCacheLaws.
