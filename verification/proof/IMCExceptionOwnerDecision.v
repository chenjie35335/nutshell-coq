From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths.
From NutProof Require IMCExceptionReferenceOriginRows.
Module IMCExceptionOwnerDecision.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionFaultRowsAddress.IMCExceptionFaultRowsAddress.
Import IMCExceptionReferenceOriginRows.IMCExceptionReferenceOriginRows.
Local Opaque Store.acc.
Definition selected_fault (s:Store.t) (i:instruction) :=
 is_zero (Store.acc (key i) s)=false /\ event_condition i s.

Lemma split_eq (T:eqType) (x y:T): x=y \/ x<>y.
Proof.
 case E:(x==y);first by left;apply/eqP.
 right. move=>Same. by rewrite Same eqxx in E.
Qed.
Lemma condition_case s i:event_condition i s \/ ~event_condition i s.
Proof.
 destruct i; cbn [event_condition address_condition]; try exact (or_introl I);
   exact(split_eq _ _ _).
Qed.
Lemma decision_in s (rows:seq instruction) :
 (exists i,List.In i rows /\ selected_fault s i) \/
 (forall i,List.In i rows -> ~ selected_fault s i).
Proof.
 elim:rows=>[|i rest IH].
 - right. by move=>j [].
 - destruct IH as [[j [In Hit]]|Miss].
   + left. exists j. split;last exact Hit. by right.
   + have Decide:selected_fault s i \/ ~selected_fault s i.
     { case E:(is_zero(Store.acc(key i)s)).
       - right. move=>[Bad _]. by rewrite E in Bad.
       - destruct(condition_case s i) as [Good|Bad].
         + left. exact(conj E Good).
         + right. move=>[_ Good]. exact(Bad Good). }
     destruct Decide as [Hit|Absent].
     * left. exists i. split;last exact Hit. by left.
     * right. move=>j [Same|In].
       -- subst j. exact Absent.
       -- exact(Miss j In).
Qed.

(* The negative result leaves the residual event policy open. It does
   not imply all reference events are absent. *)
Theorem classify s :
 (exists i,selected_fault s i) \/ (forall i,~selected_fault s i).
Proof.
 destruct (decision_in s instructions) as [[i [_ Hit]]|Miss].
 - left. by exists i.
 - right. move=>i. exact(Miss i (all_instructions i)).
Qed.
Theorem ordinary s :
 (is_zero (Store.acc 8902%num s)=true ->
  is_zero (Store.acc 9772%num s)=false ->
  is_zero (Store.acc 14810%num s)=true) \/
 (is_zero (Store.acc 8902%num s)=true /\
  is_zero (Store.acc 9772%num s)=false /\
  is_zero (Store.acc 14810%num s)=false).
Proof.
 case:(is_zero(Store.acc 8902%num s));case:(is_zero(Store.acc 9772%num s));
 case:(is_zero(Store.acc 14810%num s));intuition discriminate.
Qed.
Print Assumptions classify.
Print Assumptions ordinary.
End IMCExceptionOwnerDecision.
