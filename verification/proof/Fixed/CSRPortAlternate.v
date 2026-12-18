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
Module CSRPortAlternate.
Import FixedCSRForeignBindings.FixedCSRForeignBindings.
Local Notation snapshot := CheckerSnapshot.CheckerSnapshot.snapshot.
Local Notation nodes := CheckerSnapshot.CheckerSnapshot.nodes.
Local Notation widths := FixedCSRForeignWidths.FixedCSRForeignWidths.widths.
Local Notation active := FixedCSRSelect.FixedCSRSelect.active.
Local Notation code := FixedCSRSelect.FixedCSRSelect.literal32.

Local Notation select := FixedCSRCommon.FixedCSRCommon.select.
Definition test64884:=Test (64884%num) (64884%num) (75131%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; true; true; true] Bare.
Definition test64910:=Test (64910%num) (64910%num) (75130%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; false; true; true] Bare.
Definition test64936:=Test (64936%num) (64936%num) (75129%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; true; false; true] Bare.
Definition test64962:=Test (64962%num) (64962%num) (75128%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; false; false; true] Bare.
Definition test64988:=Test (64988%num) (64988%num) (75127%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true; false; false; false; false; false; true] Bare.
Definition test65014:=Test (65014%num) (65014%num) (75126%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; false; false; false; true; true] Bare.
Definition test65038:=Test (65038%num) (65038%num) (75613%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; true; false; false; true; true] Bare.
Definition test65191:=Test (65191%num) (65191%num) (75112%num) [:: true; true; true; true; true; true; true] [:: true; true; true; true; false; true; true] Bare.
Definition test45344:=Test (45344%num) (45344%num) (75637%num) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; true] Bare.
Definition test45115:=Test (45115%num) (45115%num) (75638%num) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; true; true] Bare.
Definition extras := [::test64884;test64910;test64936;test64962;test64988;test65014;test65038;test65191;test45344;test45115].
Definition coordinates := [::27117;27118;27120;27121;27123;27124;27126;27127;27129;27130;27132;27133;26582;26583;27185;27186;26510;26511;26507;26508].
Lemma source_locations : select coordinates = flatten (map circuit extras).
Proof. vm_compute. reflexivity. Qed.
Lemma bounded : let n:=size lo_module_0_stmts in all (fun i=>i<n) coordinates.
Proof. vm_compute. reflexivity. Qed.
Lemma verified : all valid extras.
Proof. vm_compute. reflexivity. Qed.
Lemma incompatible f : all (conflict f) extras.
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp coordinates.
Lemma installed t st : List.In t extras -> List.In st (circuit t) -> List.In st lo_module_0_stmts.
Proof.
 move=> Row H. have Slot:=nested circuit extras t st Row H.
 rewrite -source_locations in Slot. apply (selected_nth_member (@Sskip VarOrder.T) _ coordinates).
 - move=> i X. exact (N.all_list_member _ _ _ _ bounded X).
 - exact Slot.
Qed.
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
Lemma rejected f t : active s f=true -> List.In t extras ->
 TE.vtyp (hit t) te=Fuint 1 /\ Store.acc (hit t) s=[::false].
Proof.
 move=> Sel In. have [/andP [M L] _]:=andP (N.all_list_member _ _ _ _ verified In).
 have T:=widths snap 19145%num 32 Logic.eq_refl.
 have D:=nodes snap _ _ (installed t (band t) In ltac:(by left)).
 have K:=nodes snap _ _ (installed t (compare t) In ltac:(right;by left)).
 have [Ty V]:=band_literal_node _ _ _ _ _ _ _ _ _ _ M Logic.eq_refl T D.
 have Size:size (Store.acc (filtered t) s) = 32 by rewrite V fit_uint_low size_low.
 have Eq:=equal_literal_node _ _ _ _ _ _ _ _ _ _ L Logic.eq_refl Size Ty K.
 have Bad:=DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 32
  (Store.acc 19145%num s) common (padded (mask t)) (code f) (padded (tag t))
  (size_from_nat _ _) (padded_size _ M) (N.all_list_member _ _ _ _ (incompatible f) In) (masked s f Sel).
 split;first exact (proj1 K).
 rewrite V fit_uint_low in Eq.
 change (Store.acc (hit t) s=[::padded (tag t) == low 32 (andB (Store.acc 19145%num s) (padded (mask t)))]) in Eq.
 by rewrite Eq (negbTE Bad).
Qed.
Lemma closed f : active s f=true ->
 Store.acc 64884%num s=[::false] /\
 Store.acc 64910%num s=[::false] /\
 Store.acc 64936%num s=[::false] /\
 Store.acc 64962%num s=[::false] /\
 Store.acc 64988%num s=[::false] /\
 Store.acc 65014%num s=[::false] /\
 Store.acc 65038%num s=[::false] /\
 Store.acc 65191%num s=[::false] /\
 Store.acc 45344%num s=[::false] /\
 Store.acc 45115%num s=[::false].
Proof.
 move=> Selected.
 split;first exact (proj2 (rejected f test64884 Selected ltac:(unfold extras;repeat first [left;reflexivity|right]))).
 split;first exact (proj2 (rejected f test64910 Selected ltac:(unfold extras;repeat first [left;reflexivity|right]))).
 split;first exact (proj2 (rejected f test64936 Selected ltac:(unfold extras;repeat first [left;reflexivity|right]))).
 split;first exact (proj2 (rejected f test64962 Selected ltac:(unfold extras;repeat first [left;reflexivity|right]))).
 split;first exact (proj2 (rejected f test64988 Selected ltac:(unfold extras;repeat first [left;reflexivity|right]))).
 split;first exact (proj2 (rejected f test65014 Selected ltac:(unfold extras;repeat first [left;reflexivity|right]))).
 split;first exact (proj2 (rejected f test65038 Selected ltac:(unfold extras;repeat first [left;reflexivity|right]))).
 split;first exact (proj2 (rejected f test65191 Selected ltac:(unfold extras;repeat first [left;reflexivity|right]))).
 split;first exact (proj2 (rejected f test45344 Selected ltac:(unfold extras;repeat first [left;reflexivity|right]))).
 exact (proj2 (rejected f test45115 Selected ltac:(unfold extras;repeat first [left;reflexivity|right]))).
Qed.
End Runtime.
Print Assumptions closed.
End CSRPortAlternate.
