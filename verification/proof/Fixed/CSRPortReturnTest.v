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
From NutFixed Require Import CSRPortAlternate.
Module CSRPortReturnTest.
Import CSRPortAlternate.CSRPortAlternate.
Import FixedCSRForeignBindings.FixedCSRForeignBindings.
Local Notation snapshot := CheckerSnapshot.CheckerSnapshot.snapshot.
Local Notation nodes := CheckerSnapshot.CheckerSnapshot.nodes.
Local Notation widths := FixedCSRForeignWidths.FixedCSRForeignWidths.widths.
Definition encoded s t := padded (tag t) == low 32 (andB (Store.acc 19145%num s) (padded (mask t))).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma real t : List.In t extras -> Store.acc (hit t) s=[::encoded s t].
Proof.
 move=> In. have [/andP [M L] _]:=andP (N.all_list_member _ _ _ _ verified In).
 have T:=widths snap 19145%num 32 Logic.eq_refl.
 have D:=nodes snap _ _ (installed t (band t) In ltac:(by left)).
 have K:=nodes snap _ _ (installed t (compare t) In ltac:(right;by left)).
 have [Ty V]:=band_literal_node _ _ _ _ _ _ _ _ _ _ M Logic.eq_refl T D.
 have Size:size (Store.acc (filtered t) s) = 32 by rewrite V fit_uint_low size_low.
 have Eq:=equal_literal_node _ _ _ _ _ _ _ _ _ _ L Logic.eq_refl Size Ty K.
 rewrite V fit_uint_low in Eq. exact Eq.
Qed.
Theorem commands :
 Store.acc 45115%num s=[::encoded s test45115] /\ Store.acc 45344%num s=[::encoded s test45344].
Proof.
 split.
 - exact (real test45115 ltac:(do 9 right;by left)).
 - exact (real test45344 ltac:(do 8 right;by left)).
Qed.
End Runtime.
Print Assumptions commands.
End CSRPortReturnTest.
