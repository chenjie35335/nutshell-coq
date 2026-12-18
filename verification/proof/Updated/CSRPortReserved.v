From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutUpdated Require Import CSRPortArithmetic CSRPortData CSRPortDecode DUTAdd64Cone CSRPortTrapLogic.
Import CSRPortArithmetic.CSRPortArithmetic CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode.
Module CSRPortReserved.
Definition epc_mask := false :: ones 63.
Definition vec_mask := true :: false :: ones 62.
Definition irq_mask := [::false;true;false;false;false;true;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
Definition exc_mask := [::true;true;true;true;true;true;true;true;true;true;false;true;true;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
Definition irq_keep := zext 54 (invB ([::false;true;false;false;false;true;false;false;false;true])).
Definition exc_keep := zext 48 (invB ([::true;true;true;true;true;true;true;true;true;true;false;true;true;true;false;true])).
Definition merge mask prior source := union (inter prior (invert mask)) (inter source mask).
Definition direct mask keep prior source := union (inter source mask) (inter prior keep).
Lemma simplify prior source mask :
 size prior = 64 -> size source = 64 -> size mask = 64 ->
 merge mask prior source = orB (andB prior (invB mask)) (andB source mask).
Proof.
 move=> P S M. unfold merge,union,inter,invert,norm.
 have I : size (invB mask) = 64 by rewrite size_invB M.
 have L : size (andB prior (invB mask)) = 64 by rewrite size_andB P I.
 have R : size (andB source mask) = 64 by rewrite size_andB S M.
 rewrite (dut_fit_at_width _ _ I) (dut_fit_at_width _ _ L) (dut_fit_at_width _ _ R).
 apply dut_fit_at_width. by rewrite size_orB L R.
Qed.
Lemma tail_merge n x y :
 size x = n -> size y = n ->
 orB (andB x (zeros n)) (andB y (ones n)) = y.
Proof.
 move=> X Y. have H := andB0 x. have K := andB1 y. have G := or0B y.
 rewrite X in H. rewrite Y in K,G. by rewrite H K G.
Qed.
Lemma epc_preserved prior source : size prior = 64 -> size source = 64 ->
 nth false prior 0 = nth false source 0 -> merge epc_mask prior source = source.
Proof.
 move=> P S. rewrite (simplify _ _ epc_mask P S Logic.eq_refl).
 case: prior P => [|a x] //= P. case: source S => [|b y] //= S.
 move=> E. subst b. have X : size x = 63 by injection P.
 have Y : size y = 63 by injection S.
 change (orB (andB (a::x) (true::zeros 63)) (andB (a::y) (false::ones 63)) = a::y).
 rewrite !andB_cons orB_cons (tail_merge 63 x y X Y). by case: a.
Qed.
Lemma vec_preserved prior source : size prior = 64 -> size source = 64 ->
 nth false prior 1 = nth false source 1 -> merge vec_mask prior source = source.
Proof.
 move=> P S. rewrite (simplify _ _ vec_mask P S Logic.eq_refl).
 case: prior P => [|a [|b x]] //= P. case: source S => [|c [|d y]] //= S.
 move=> E. subst d. have X : size x = 62 by injection P.
 have Y : size y = 62 by injection S.
 change (orB (andB (a::b::x) (false::true::zeros 62)) (andB (c::b::y) (true::false::ones 62)) = c::b::y).
 rewrite !andB_cons !orB_cons (tail_merge 62 x y X Y). by case: a; case: b; case: c.
Qed.
Lemma direct_mask mask keep prior source :
 inter prior keep = zeros 64 -> direct mask keep prior source = inter source mask.
Proof. move=> H. rewrite /direct H. exact (right_id _). Qed.
Lemma reference_mask mask prior source :
 inter prior (invert mask) = zeros 64 -> merge mask prior source = inter source mask.
Proof. move=> H. rewrite /merge H. exact (left_id _). Qed.
Lemma band_literal choices phase te s v x w bits :
 CSRPortDecode.CSRPortDecode.node choices phase te s v (@Eprim_binop VarOrder.T Band (Eref x) (@Econst VarOrder.T (Fuint w) bits)) ->
 TE.vtyp x te = Fuint 64 -> w <= 64 ->
 word te s v (inter (Store.acc x s) (zext (64-w) (literal w bits))).
Proof.
 move=> E T W.
 have [Typ _] := E. cbn [LoFirrtl.type_of_fexpr] in Typ. rewrite T in Typ.
 have V := CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ E T.
 change (TE.vtyp v te = Fuint (maxn 64 w)) in Typ.
 rewrite (maxn_idPl W) in Typ. split; first exact Typ.
 change (Store.acc v s = LoCircuit.LoCircuit.fit (Fuint (maxn 64 w))
 (andB (zext (maxn 64 w - 64) (Store.acc x s)) (zext (maxn 64 w - w) (literal w bits)))) in V.
 rewrite (maxn_idPl W) subnn zext0 in V. exact V.
Qed.
Lemma band_wire choices phase te s v x y w bits :
 CSRPortDecode.CSRPortDecode.node choices phase te s v (bin Band x y) ->
 TE.vtyp x te = Fuint 64 -> TE.vtyp y te = Fuint w -> Store.acc y s = bits ->
 w <= 64 -> word te s v (inter (Store.acc x s) (zext (64-w) bits)).
Proof.
 move=> E T Y B W.
 have [Typ _] := E. unfold bin in Typ. cbn [LoFirrtl.type_of_fexpr] in Typ. rewrite T Y in Typ.
 have V := CSRPortTrapLogic.CSRPortTrapLogic.binary _ _ _ _ _ _ _ _ _ _ E T Y.
 change (TE.vtyp v te = Fuint (maxn 64 w)) in Typ.
 rewrite (maxn_idPl W) in Typ. split; first exact Typ.
 change (Store.acc v s = LoCircuit.LoCircuit.fit (Fuint (maxn 64 w))
 (andB (zext (maxn 64 w - 64) (Store.acc x s)) (zext (maxn 64 w - w) (Store.acc y s)))) in V.
 rewrite (maxn_idPl W) subnn zext0 B in V. exact V.
Qed.
Print Assumptions epc_preserved.
Print Assumptions vec_preserved.
End CSRPortReserved.
