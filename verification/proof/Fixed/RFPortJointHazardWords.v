From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import CheckerRows ForwardNodes RFPortJointNoAGates.
Module RFJointHazardWords.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes CSRRead RFJointNoAGates.
Definition check a b :=
 let eq:=C.fit (Fuint 1) (E.ebinop_op (Bcomp Beq) (Fuint 5) (Fuint 5) a b) in
 let nz:=C.fit (Fuint 1) (E.ebinop_op (Bcomp Bneq) (Fuint 5) (Fuint 1) a [::false]) in
 (eq==[::to_nat b==to_nat a]) && (nz==[::to_nat a!=0]).
Lemma table:all (fun a=>all (check a) (words 5)) (words 5).
Proof. vm_compute;reflexivity. Qed.
Theorem compare_words a b : size a=5 -> size b=5 ->
 C.fit (Fuint 1) (E.ebinop_op (Bcomp Beq) (Fuint 5) (Fuint 5) a b)=[::to_nat b==to_nat a] /\
 C.fit (Fuint 1) (E.ebinop_op (Bcomp Bneq) (Fuint 5) (Fuint 1) a [::false])=[::to_nat a!=0].
Proof.
 move=> A B. have /andP[/eqP X /eqP Y]:=allP (allP table a (listed _ _ A)) b (listed _ _ B).
 exact (conj X Y).
Qed.
End RFJointHazardWords.
