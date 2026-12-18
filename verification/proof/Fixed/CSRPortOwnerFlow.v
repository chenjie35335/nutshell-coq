From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import CSRPortData DUTAdd64Cone CSRZero.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import CSRPortData.CSRPortData.
Module CSRPortOwnerFlow.
Export SharedCircuitAliases.ExportCircuit.
Module L := LoFirrtl.
Export SharedCircuitAliases.ExportNodes.
Lemma value_ref id store te : C.value (@Eref VarOrder.T id) store te=Store.acc id store.
Proof. reflexivity. Qed.
Definition portion (s:Store.t) (i:VarOrder.T) := low 12 (Store.acc i s).
Lemma narrow width x : 12 <= width ->
 low 12 (C.fit (Fuint width) x) = low 12 x.
Proof. move=> H. by rewrite dut_fit_uint_low low_low. Qed.
Lemma bottom n x : extract n 0 x = low (n+1) x.
Proof. rewrite /extract subn0. have H := high_size (low (n+1) x). by rewrite size_low in H. Qed.
Lemma fitted x : size x = 12 -> low 12 x = x.
Proof. move=> E. have H:=low_size x. by rewrite E in H. Qed.
Section Run.
Variables (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (phase:LoFormalExpr.LoFormalExpr.formal_phase) (te:TE.env) (s:Store.t).
Local Notation node := (N.final_node_equation choices phase [::] te s).
Lemma link v x w :
 node v (@Eref VarOrder.T x) -> TE.vtyp x te = Fuint w ->
 Store.acc v s = C.fit (Fuint w) (Store.acc x s).
Proof.
 move=> E T. have [_ V]:= CSRZero.CSRZero.node _ _ _ _ _ _ _ E Logic.eq_refl.
 rewrite value_ref in V. cbn [L.type_of_fexpr] in V. by rewrite T in V.
Qed.
Lemma select v c x y w :
 node v (@Emux VarOrder.T (Eref c) (Eref x) (Eref y)) ->
 TE.vtyp x te = Fuint w -> TE.vtyp y te = Fuint w -> 12 <= w ->
 portion s v = if active s c then portion s x else portion s y.
Proof.
 move=> E X Y Bound. have [_ V]:= CSRZero.CSRZero.node _ _ _ _ _ _ _ E Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [L.type_of_fexpr] in V. rewrite X Y in V.
 change (Store.acc v s = C.fit (Fuint (maxn w w))
   (if active s c then zext (Nat.max w w-w) (Store.acc x s)
    else zext (Nat.max w w-w) (Store.acc y s))) in V.
 rewrite maxnn Nat.max_id subnn !zext0 in V.
 rewrite /portion V (narrow _ _ Bound). by case:(active s c).
Qed.
Lemma accept v c x w a :
 node v (@Emux VarOrder.T (Eref c) (Eref x) (@Econst VarOrder.T (Fuint w) a)) ->
 TE.vtyp x te = Fuint w -> 12 <= w -> active s c = true ->
 portion s v = portion s x.
Proof.
 move=> E X Bound Live. have [_ V]:= CSRZero.CSRZero.node _ _ _ _ _ _ _ E Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [L.type_of_fexpr] in V. rewrite X in V.
 unfold active in Live. rewrite Live in V.
 change (Store.acc v s = C.fit (Fuint (maxn w w)) (zext (Nat.max w w-w) (Store.acc x s))) in V.
 rewrite maxnn Nat.max_id subnn !zext0 in V. by rewrite /portion V (narrow _ _ Bound).
Qed.
Lemma slice v x hi lo :
 node v (@Eprim_unop VarOrder.T (Uextr hi lo) (Eref x)) ->
 Store.acc v s = extract hi lo (Store.acc x s).
Proof.
 move=> [_ [y [E Z]]]. change (Some (extract hi lo (Store.acc x s)) = Some y) in E.
 have H:= Some_inj E. subst y.
 change (Store.acc v s = C.fit (Fuint (hi-lo+1)) (extract hi lo (Store.acc x s))) in Z.
 by rewrite Z dut_fit_at_width // size_extract.
Qed.
Lemma combine v x y :
 node v (@Eprim_binop VarOrder.T Bcat (Eref x) (Eref y)) ->
 TE.vtyp x te = Fuint 52 -> TE.vtyp y te = Fuint 12 ->
 size (Store.acc y s) = 12 ->
 portion s v = Store.acc y s.
Proof.
 move=> E X Y Len. have [_ V]:= CSRZero.CSRZero.node _ _ _ _ _ _ _ E Logic.eq_refl.
 rewrite value_binary !value_ref in V. cbn [L.type_of_fexpr] in V. rewrite X Y in V.
 change (Store.acc v s = C.fit (Fuint 64) (Store.acc y s ++ Store.acc x s)) in V.
 by rewrite /portion V (narrow 64 _ Logic.eq_refl) low_size_cat.
Qed.
End Run.
End CSRPortOwnerFlow.
