From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutUpdated Require Import CSRPortWritePolicy CSRPortTransaction CSRPortIssueEnable CSRPortOpcode
 CSRPortDecode CSRPortALU CSRPortData CSRPortIntent CSRPortSilent CSRPortRelaxed CSRPortRequestsPlain DUTAdd64Cone.
From NutUpdated Require Import CSRPortActivity.
From NutUpdated Require Import CSRPortPlainRead CSRPortPlainAccess CSRPortPlainMatch
 CSRPortPlainGroup CSRPortPlainOther CSRPortPlainOmit.
Module CSRPortPlainChoose.
Import CSRPortTransaction.CSRPortTransaction CSRPortPlainRead.CSRPortPlainRead
 CSRPortPlainMatch.CSRPortPlainMatch CSRPortPlainGroup.CSRPortPlainGroup
 CSRPortPlainOther.CSRPortPlainOther CSRPortPlainOmit.CSRPortPlainOmit.
Definition issue q y :=
 RequestsRelaxed.issue q y /\ RequestsAddr.issue q y /\ RequestsConfig.issue q y.
Definition ports := [::MScratch; SScratch; Config0; Config1; Addr3; Addr2; Addr1; Addr0; Config3; Config2; STVec; SCounterEn].
Lemma decide y :
 (exists r, Store.acc 19671%num y = from_nat 12 (number r)) \/
 (forall n, List.In n ids -> Store.acc 19671%num y <> from_nat 12 n).
Proof.
 change ((exists r, Store.acc 19671%num y = from_nat 12 (number r)) \/
 (forall n, List.In n (map number ports) -> Store.acc 19671%num y <> from_nat 12 n)).
 generalize ports. elim=> [|p ps IH].
 - right. by move=> n [].
 - case:IH=>[H|Other];first by left.
   case E:(Store.acc 19671%num y == from_nat 12 (number p)).
   + left. exists p. exact (eqP E).
   + right. move=> n [<-|In];last exact (Other n In).
     move=> Eq. by rewrite Eq eqxx in E.
Qed.
Theorem choose x y f :
 fetched f y ->
 Store.acc 78886%num x = Store.acc 19671%num y ->
 size (Store.acc 19671%num y) = 12 ->
 size (Store.acc 79007%num x) = 1 ->
 ((exists r, Store.acc 19671%num y = from_nat 12 (number r)) ->
    matched f x y /\ size (Store.acc 19671%num y) = 12 /\
    forall r, eligible x y f (register r) (number r)) ->
 issue (Some x) y.
Proof.
 move=> Fetch Same Len En Build.
 case:(decide y)=>[Here|Out].
 - have [M [_ A]]:=Build Here. split.
   + exact (issueRelaxed _ _ _ Fetch M Len (conj (A MScratch) (conj (A SScratch) (conj (A Config0) (A Config1))))).
   + split.
     * exact (issueAddr _ _ _ Fetch M Len (conj (A Addr3) (conj (A Addr2) (conj (A Addr1) (A Addr0))))).
     * exact (issueConfig _ _ _ Fetch M Len (conj (A Config3) (conj (A Config2) (conj (A STVec) (A SCounterEn))))).
 - apply requests. move=> n In. right. exists x,f.
   split;first reflexivity. split;first exact Fetch. split;first exact Same.
   split;first exact En. split;first by rewrite Same.
   case Hit:(CSRPortWritePolicy.CSRPortWritePolicy.hit y n);last reflexivity.
   exact (False_rect _ (Out n In (CSRPortPlainAccess.CSRPortPlainAccess.selected_address _ _ Len Hit))).
Qed.
Lemma idle q y : disabled q -> unrelated y -> issue q y.
Proof. move=> Off Other. apply requests. move=> n _. left. exact (conj Off Other). Qed.
Print Assumptions choose.
Print Assumptions idle.
End CSRPortPlainChoose.
