From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts X0ConnectionEquations.

Module CSRZero.
Export SharedCircuitAliases.ExportCircuit.
Export SharedCircuitAliases.ExportNodes.
Export SharedCircuitAliases.ExportExpression.
Module L := LoFirrtl.
Module X := X0ConnectionEquations.X0ConnectionEquations.

Lemma and_zero_aux xs n : andB xs (zeros n) = zeros (maxn (size xs) n).
Proof.
 have H := andB0 (zext (n - size xs) xs).
 rewrite size_zext -maxnE in H.
 rewrite /andB /lift0 /lift extzip_zip size_zeros.
 rewrite /andB /lift0 /lift extzip_zip_ss in H.
 - change (copy (size xs - n) b0) with (zeros (size xs - n)).
   rewrite zeros_cats -maxnE maxnC. exact H.
 - by rewrite size_zext size_zeros maxnE.
Qed.

Lemma fit_zero w n : C.fit (Fuint w) (zeros n) = zeros w.
Proof.
 rewrite /C.fit /= size_zeros zext_zero take_zeros addnC -maxnE.
 by rewrite (minn_idPl (leq_maxr n w)).
Qed.

Section Equations.
Variables (choices : F.invalid_choices) (phase : F.formal_phase) (path : C.path)
 (te : TE.env) (s : Store.t).
Definition z v w := TE.vtyp v te = Fuint w /\ Store.acc v s = zeros w.
Definition equation (st:C.stmt) : Prop :=
 match st with
 | Snode v e => N.final_node_equation choices phase path te s v e
 | Sfcnct v e => X.final_connection_equation choices phase path te s v e
 | _ => False
 end.
Lemma node v e :
 N.final_node_equation choices phase path te s v e ->
 F.invalid_free e = true ->
 TE.vtyp v te = L.type_of_fexpr e te /\
 Store.acc v s = C.fit (L.type_of_fexpr e te) (C.value e s te).
Proof.
 move=> [T [word [V A]]] Free.
 rewrite (F.invalid_free_value e choices phase path _ s te Free) in V.
 inversion V; subst word. by split.
Qed.
Lemma alias v x w :
 N.final_node_equation choices phase path te s v (@Eref VarOrder.T x) ->
 z x w -> z v w.
Proof.
 move=> Eq [Tx Zx]. have [T A] := node _ _ Eq Logic.eq_refl.
 change (Store.acc v s = C.fit (TE.vtyp x te) (Store.acc x s)) in A.
 rewrite Tx Zx fit_zero in A. split; [by rewrite -Tx|exact A].
Qed.
Lemma connect v x w w' :
 X.final_connection_equation choices phase path te s v (@Eref VarOrder.T x) ->
 TE.vtyp v te = Fuint w -> z x w' -> z v w.
Proof.
 move=> [word [E A]] T [_ Zx].
 change (Some (Store.acc x s) = Some word) in E.
 rewrite -(Some_inj E) T Zx fit_zero in A. by split.
Qed.
Lemma mask v x :
 N.final_node_equation choices phase path te s v
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T x) (@Econst VarOrder.T (Fuint 64) (zeros 64))) ->
 TE.vtyp x te = Fuint 64 -> z v 64.
Proof.
 move=> Eq Tx. have [T A] := node _ _ Eq Logic.eq_refl.
 rewrite value_binary in A. cbn [L.type_of_fexpr] in T,A.
 rewrite Tx in T,A. split; first exact T.
 change (Store.acc v s = C.fit (Fuint 64)
   (andB (zext 0 (Store.acc x s)) (zeros 64))) in A.
 by rewrite and_zero_aux fit_zero in A.
Qed.
Lemma keep v x y w :
 N.final_node_equation choices phase path te s v
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T x) (@Eref VarOrder.T y)) ->
 z x w -> TE.vtyp y te = Fuint 64 -> Store.acc y s = ones 64 ->
 (w = 32 \/ w = 64) -> z v 64.
Proof.
 move=> Eq [Tx Zx] Ty Vy W. have [T A] := node _ _ Eq Logic.eq_refl.
 rewrite value_binary in A. cbn [L.type_of_fexpr] in T,A.
 change (C.value (@Eref VarOrder.T x) s te) with (Store.acc x s) in A.
 change (C.value (@Eref VarOrder.T y) s te) with (Store.acc y s) in A.
 rewrite Tx Ty in T,A. rewrite Zx Vy in A.
 destruct W as [W|W]; subst w; split; [exact T|exact A|exact T|exact A].
Qed.
Lemma complement v :
 N.final_node_equation choices phase path te s v
 (@Eprim_unop VarOrder.T Unot (@Econst VarOrder.T (Fuint 64) (zeros 64))) ->
 TE.vtyp v te = Fuint 64 /\ Store.acc v s = ones 64.
Proof. move=> Eq. exact (node _ _ Eq Logic.eq_refl). Qed.
Lemma merge v x y :
 N.final_node_equation choices phase path te s v
 (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T x) (@Eref VarOrder.T y)) ->
 z x 64 -> z y 64 -> z v 64.
Proof.
 move=> Eq [Tx Zx] [Ty Zy]. have [T A] := node _ _ Eq Logic.eq_refl.
 rewrite value_binary in A. cbn [L.type_of_fexpr] in T,A.
 change (C.value (@Eref VarOrder.T x) s te) with (Store.acc x s) in A.
 change (C.value (@Eref VarOrder.T y) s te) with (Store.acc y s) in A.
 rewrite Tx Ty in T,A. rewrite Zx Zy in A. split; [exact T|exact A].
Qed.
Lemma mux v c x y w1 w2 :
 N.final_node_equation choices phase path te s v
 (@Emux VarOrder.T (@Eref VarOrder.T c) (@Eref VarOrder.T x) (@Eref VarOrder.T y)) ->
 z x w1 -> z y w2 -> z v (maxn w1 w2).
Proof.
 move=> Eq [Tx Zx] [Ty Zy]. have [T A] := node _ _ Eq Logic.eq_refl.
 have E : C.value (@Emux VarOrder.T (@Eref VarOrder.T c) (@Eref VarOrder.T x)
   (@Eref VarOrder.T y)) s te =
   (if ~~ is_zero (Store.acc c s)
    then zext (Nat.max w1 w2 - w1) (Store.acc x s)
    else zext (Nat.max w1 w2 - w2) (Store.acc y s)).
 { unfold C.value. simpl. by rewrite Tx Ty. }
 rewrite E Zx Zy in A. cbn [L.type_of_fexpr] in T,A.
 rewrite Tx Ty in T,A. split; first exact T.
 by case: (~~ is_zero (Store.acc c s)) A => A; rewrite zext_zero fit_zero in A.
Qed.
Lemma extract32 v x :
 N.final_node_equation choices phase path te s v
 (@Eprim_unop VarOrder.T (Uextr 31 0) (@Eref VarOrder.T x)) ->
 z x 64 -> z v 32.
Proof.
 move=> Eq [Tx Zx]. have [T A] := node _ _ Eq Logic.eq_refl.
 have E : C.value (@Eprim_unop VarOrder.T (Uextr 31 0) (@Eref VarOrder.T x)) s te = zeros 32.
 { unfold C.value. simpl. rewrite ?Tx Zx. reflexivity. }
 rewrite E in A. cbn [L.type_of_fexpr] in T,A. rewrite ?Tx in T,A.
 split; [exact T|exact A].
Qed.
Lemma compare v x y w :
 N.final_node_equation choices phase path te s v
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T x) (@Eref VarOrder.T y)) ->
 z x w -> z y w -> (w = 32 \/ w = 64) -> Store.acc v s = [::true].
Proof.
 move=> Eq [Tx Zx] [Ty Zy] W. have [T A] := node _ _ Eq Logic.eq_refl.
 rewrite value_binary in A. cbn [L.type_of_fexpr] in A.
 change (C.value (@Eref VarOrder.T x) s te) with (Store.acc x s) in A.
 change (C.value (@Eref VarOrder.T y) s te) with (Store.acc y s) in A.
 rewrite Tx Ty Zx Zy in A. destruct W as [W|W]; subst w; exact A.
Qed.
End Equations.
End CSRZero.
