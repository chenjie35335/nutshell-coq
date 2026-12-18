From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutProof Require Import DecoderMaskDisjoint.
From NutFixed Require Import CheckerSnapshot FixedCSRSelect FixedCSRForeignWidths FixedCSRForeignBindings.
Module FixedCSRForeign.
Import FixedCSRForeignBindings.FixedCSRForeignBindings.
Local Notation snapshot := CheckerSnapshot.CheckerSnapshot.snapshot.
Local Notation nodes := CheckerSnapshot.CheckerSnapshot.nodes.
Local Notation widths := FixedCSRForeignWidths.FixedCSRForeignWidths.widths.
Local Notation active := FixedCSRSelect.FixedCSRSelect.active.
Local Notation code := FixedCSRSelect.FixedCSRSelect.literal32.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp tests.
Lemma padded_size b : size b <= 32 -> size (padded b) = 32.
Proof.
 move=> Len. by rewrite /padded size_zext -maxnE (maxn_idPr Len).
Qed.
Lemma masked s f : active s f=true -> code f == low 32 (andB (Store.acc 19145%num s) common).
Proof.
 change ((code f == C.fit (Fuint 32) (andB (zext 0 (Store.acc 19145%num s)) common))=true -> is_true (code f == low 32 (andB (Store.acc 19145%num s) common))).
 by rewrite zext0 fit_uint_low.
Qed.
Section Runtime.
Context {choices phase states state te} (snap:snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma rejected f t : active s f=true -> List.In t tests ->
 TE.vtyp (hit t) te=Fuint 1 /\ Store.acc (hit t) s=[::false].
Proof.
 move=> Sel In. have [/andP [M L] _]:=andP (N.all_list_member _ _ _ _ checked In).
 have T:=widths snap 19145%num 32 Logic.eq_refl.
 have D:=nodes snap _ _ (member t (band t) In ltac:(by left)).
 have K:=nodes snap _ _ (member t (compare t) In ltac:(right;by left)).
 have [Ty V]:=band_literal_node _ _ _ _ _ _ _ _ _ _ M Logic.eq_refl T D.
 have Size:size (Store.acc (filtered t) s) = 32 by rewrite V fit_uint_low size_low.
 have Eq:=equal_literal_node _ _ _ _ _ _ _ _ _ _ L Logic.eq_refl Size Ty K.
 have Bad:=DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 32
  (Store.acc 19145%num s) common (padded (mask t)) (code f) (padded (tag t))
  (size_from_nat _ _) (padded_size _ M) (N.all_list_member _ _ _ _ (disjoint f) In) (masked s f Sel).
 split;first exact (proj1 K).
 rewrite V fit_uint_low in Eq.
 change (Store.acc (hit t) s=[::padded (tag t) == low 32 (andB (Store.acc 19145%num s) (padded (mask t)))]) in Eq.
 by rewrite Eq (negbTE Bad).
Qed.
Theorem disabled f t : active s f=true -> List.In t tests ->
 Store.acc (gate t) s=[::false].
Proof.
 move=> Sel In. have [Ty V]:=rejected f t Sel In.
 have [_ Guard]:=andP (N.all_list_member _ _ _ _ checked In).
 have Tail:forall st,List.In st (behead (behead (circuit t))) -> List.In st lo_module_0_stmts.
 { move=> st M. apply (member t st In). do 2 right. exact M. }
 cbn [circuit behead] in Tail.
 case: (other t) Guard Tail=> [|v|x e] Guard Tail.
 - by rewrite (eqP Guard).
 - have E:=nodes snap _ _ (Tail (join t (@Econst VarOrder.T (Fuint 1) [::v])) ltac:(by left)).
   rewrite (rhs _ _ _ _ _ _ _ _ _ _ E Ty) V. by destruct v.
 - have E:=nodes snap _ _ (Tail (join t (ref x)) ltac:(by left)).
   have X:=widths snap x 1 Guard.
   have [T [w [_ U]]]:=nodes snap _ _ (Tail (@Snode VarOrder.T x e) ltac:(right;by left)).
   have Size:size (Store.acc x s) = 1 by rewrite U -T X fit_uint_low size_low.
   rewrite (pair _ _ _ _ _ _ _ _ _ E Ty X) V.
   destruct (Store.acc x s) as [|a [|b l]];try discriminate. by destruct a.
Qed.
End Runtime.
Print Assumptions disabled.
End FixedCSRForeign.
