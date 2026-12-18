From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutFixed Require Import EventPortMuxLogic.
Module CSRPortFaultFold.
Import EventPortMuxLogic.EventPortMuxLogic.
Definition valid s (xs:seq id) := forall i,List.In i xs -> read s i=false.
Definition controls s (xs:seq id) b:= forall i,List.In i xs -> test s i=b.
Definition safe (on off known:seq id) (g:gate):=
 ((g.1.2 \in off)||(g.2.1 \in known)) && ((g.1.2 \in on)||(g.2.2 \in known)).
Fixpoint disabled on off known (gs:seq gate):=
 if gs is g::tail then disabled on off (if safe on off known g then g.1.1::known else known) tail else known.
Theorem sound s on off known gs : controls s on true -> controls s off false -> valid s known ->
 (forall g,List.In g gs -> holds s g) -> valid s (disabled on off known gs).
Proof.
 move=> On Off. elim:gs known=>[|g tail IH] known Init Nodes;first exact Init.
 cbn [disabled]. apply IH;last by move=> k Mem;apply Nodes;right.
 case E:(safe on off known g);last exact Init.
 move=> i [<-|M];last exact (Init i M).
 rewrite (Nodes g (or_introl Logic.eq_refl)).
 have /andP[A B]:=E.
 case Sel:(test s g.1.2).
 - case/orP:A=>[T|T];last exact (Init _ (in_seq _ _ _ T)).
   by rewrite (Off _ (in_seq _ _ _ T)) in Sel.
 case/orP:B=>[T|T];last exact (Init _ (in_seq _ _ _ T)).
 by rewrite (On _ (in_seq _ _ _ T)) in Sel.
Qed.
Lemma single s i b : test s i=b -> controls s [::i] b.
Proof. move=> E j [<-|[]]. exact E. Qed.
Lemma pair s a b z:controls s a z -> controls s b z -> controls s (a++b) z.
Proof. move=> A B i H. case:(List.in_app_or _ _ _ H)=> In;[exact (A _ In)|exact (B _ In)]. Qed.
Lemma zero s:valid s [::0%num].
Proof. by move=> i [<-|[]]. Qed.
Print Assumptions sound.
End CSRPortFaultFold.
