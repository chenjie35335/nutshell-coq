From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
Module CSRPortIso.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module C := LoCircuit.LoCircuit.
Module L := LoFirrtl.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Definition pairs := seq (VarOrder.T * VarOrder.T).
Fixpoint compatible (known:pairs) (a b:fexpr VarOrder.T) : bool :=
 match a,b with
 | Eref x,Eref y => if x==y then true else (x,y) \in known
 | Econst _ _,Econst _ _ => a==b
 | Eprim_unop f x,Eprim_unop g y => (f==g) && compatible known x y
 | Eprim_binop f x u,Eprim_binop g y v => (f==g) && (compatible known x y && compatible known u v)
 | Emux c x u,Emux d y v => compatible known c d && (compatible known x y && compatible known u v)
 | _,_=>false end.
Fixpoint check (known:pairs) (a b:seq C.stmt) (x y:VarOrder.T) :=
 match a,b with
 | Snode i e::xs,Snode j f::ys =>
  (F.invalid_free e && F.invalid_free f) &&
  (compatible known e f && check ((i,j)::known) xs ys x y)
 | [::],[::] => (x,y) \in known
 | _,_=>false end.
Lemma unary op e store te : C.value (@Eprim_unop VarOrder.T op e) store te =
 L.eunop_op op (L.type_of_fexpr e te) (C.value e store te).
Proof.
 unfold C.value. simpl. destruct (expression_without_memory_preserves_register_store e Store.empty store te) as [word Value].
 rewrite Value. reflexivity.
Qed.
Section Equations.
Variables (choices:F.invalid_choices) (phase:F.formal_phase) (s:Store.t) (te:TE.env).
Definition agrees (known:pairs) := forall x y, (x,y) \in known ->
 TE.vtyp x te = TE.vtyp y te /\ Store.acc x s = Store.acc y s.
Lemma same a b known : agrees known -> compatible known a b ->
 L.type_of_fexpr a te = L.type_of_fexpr b te /\ C.value a s te = C.value b s te.
Proof.
 move=> Valid.
 induction a as [t w|op a IH|op a IH|op a IH b0 J|c K a IH b0 J|a IH b0 J|i] in b |- *;
 destruct b as [t' w'|op' a'|op' a'|op' a' b'|c' a' b'|a' b'|i']; cbn [compatible]; try discriminate.
 - move/eqP=> Eq. by rewrite Eq.
 - move/andP=>[/eqP <- Match]. have [T V]:=IH _ Match.
   rewrite !unary V T. split;last reflexivity.
   by destruct op; cbn [L.type_of_fexpr]; rewrite ?T.
 - move/andP=>[/eqP <- /andP[A B]]. have [T V]:=IH _ A. have [U W]:=J _ B.
   rewrite !value_binary V T W U. split;last reflexivity.
   by destruct op; cbn [L.type_of_fexpr]; rewrite ?T ?U.
 - move/andP=>[D /andP[A B]]. have [_ H]:=K _ D. have [T V]:=IH _ A. have [U W]:=J _ B.
   rewrite !value_mux H V T W U. split;last reflexivity.
   by cbn [L.type_of_fexpr]; rewrite T U.
 - case Eq:(i==i');first by move/eqP:Eq=> ->.
   move=> M. exact (Valid i i' M).
Qed.
Definition equations xs := forall i e,List.In (@Snode VarOrder.T i e) xs ->
 N.final_node_equation choices phase [::] te s i e.
Theorem sound xs ys x y known :
 equations xs -> equations ys -> agrees known -> check known xs ys x y ->
 TE.vtyp x te = TE.vtyp y te /\ Store.acc x s = Store.acc y s.
Proof.
 elim:xs ys known=>[|a xs IH] [|b ys] known X Y Ag.
 - exact (Ag x y).
 - discriminate.
 - by destruct a.
 - destruct a,b; try discriminate.
   cbn [check]. move/andP=>[/andP[A B] /andP[C0 D]].
   have [TEq VEq]:=same _ _ _ Ag C0.
   have [T U]:=node_legacy _ _ _ _ _ _ _ (X _ _ (or_introl Logic.eq_refl)) A.
   have [V W]:=node_legacy _ _ _ _ _ _ _ (Y _ _ (or_introl Logic.eq_refl)) B.
   refine (IH ys _ _ _ _ D).
   + move=> i e M. apply X. right. exact M.
   + move=> i e M. apply Y. right. exact M.
   + move=> i j. rewrite inE. move/orP=>[/eqP Pair|M]; last exact (Ag i j M).
     injection Pair => EqJ EqI. subst i. subst j. by rewrite T V U W TEq VEq.
Qed.
End Equations.
Print Assumptions sound.
End CSRPortIso.
