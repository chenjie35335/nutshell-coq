From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require DUTClassBitPatternTags DUTClassMaskConditions DecoderMaskDisjoint MstatusBitProjection.
Module CSRRegisterSourceKindDecode.


Definition operations : seq nat := [::1;2;3;5;6;7].
Definition mask : bits := from_nat 64 28799.
Definition literal op : bits := from_nat 64 (115 + 4096 * op).
Definition pattern op word : Prop := literal op == low 64 (andB word mask) = true.
Definition mask64 e := zext (64-NutProof.DUTClassMaskConditions.DUTClassMaskConditions.mask_width e) (NutProof.DUTClassMaskConditions.DUTClassMaskConditions.mask_word e).
Definition literal64 e := zext (64-NutProof.DUTClassMaskConditions.DUTClassMaskConditions.literal_width e) (NutProof.DUTClassMaskConditions.DUTClassMaskConditions.literal_word e).
Definition compatible op pair :=
 (size (mask64 (fst pair)) == 64) &&
 ((snd pair == 4) || (andB (literal op) (mask64 (fst pair)) != andB (literal64 (fst pair)) mask)).
Lemma certificate op : List.In op operations -> all (compatible op) (NutProof.DUTClassBitPatternTags.DUTClassBitPatternTags.pairs false)=true.
Proof.
 unfold operations. intros [Same|[Same|[Same|[Same|[Same|[Same|False]]]]]]; try contradiction;
 subst op; vm_compute; reflexivity.
Qed.
Definition selected_index op := match op with 1=>117 |2=>118 |3=>119 |5=>120 |6=>121 |7=>122 |_=>0 end.
Definition default_pair := (NutProof.DUTClassMaskConditions.DUTClassMaskConditions.Entry 0%num 0%num 0 [::] 0 [::],0).
Definition selected op := nth default_pair (NutProof.DUTClassBitPatternTags.DUTClassBitPatternTags.pairs false) (selected_index op).
Lemma selected_bound op : List.In op operations -> selected_index op < size (NutProof.DUTClassBitPatternTags.DUTClassBitPatternTags.pairs false).
Proof.
 unfold operations. intros [Same|[Same|[Same|[Same|[Same|[Same|False]]]]]]; try contradiction;
 subst op; vm_compute; reflexivity.
Qed.
Lemma selected_mask op : List.In op operations -> mask64 (fst (selected op))=mask.
Proof.
 unfold operations. intros [Same|[Same|[Same|[Same|[Same|[Same|False]]]]]]; try contradiction;
 subst op; vm_compute; reflexivity.
Qed.
Lemma selected_literal op : List.In op operations -> literal64 (fst (selected op))=literal op.
Proof.
 unfold operations. intros [Same|[Same|[Same|[Same|[Same|[Same|False]]]]]]; try contradiction;
 subst op; vm_compute; reflexivity.
Qed.
Lemma normalized_match entry word :
 NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches entry word = (literal64 entry == low 64 (andB word (mask64 entry))).
Proof. by rewrite /NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches MstatusBitProjection.MstatusBitProjection.fit_uint_low. Qed.
Lemma matched_class op word pair :
 List.In op operations -> pattern op word -> List.In pair (NutProof.DUTClassBitPatternTags.DUTClassBitPatternTags.pairs false) ->
 NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches (fst pair) word=true -> snd pair=4.
Proof.
 move=> Class Pattern Member Match.
 have Cert:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate op Class) Member.
 move/andP:Cert=>[/eqP Size /orP [/eqP Tag|Different]]; first exact Tag.
 rewrite normalized_match in Match.
 have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.matching_cross 64 word mask (mask64 (fst pair))
   (literal op) (literal64 (fst pair)) (size_from_nat _ _) Size
   (elimT eqP Pattern) (elimT eqP Match).
 by rewrite Cross eqxx in Different.
Qed.
Lemma fold_unique pairs word expected :
 (forall pair, List.In pair pairs -> NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches (fst pair) word=true -> snd pair=expected) ->
 (exists pair, List.In pair pairs /\ NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches (fst pair) word=true) ->
 foldr (fun pair rest=>if NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches (fst pair) word then snd pair else rest) 0 pairs=expected.
Proof.
 elim:pairs=>[|pair tail IH] Correct [witness [Member Match]]; first contradiction.
 cbn [foldr].
 case Head:(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches (fst pair) word).
 - change (snd pair=expected). exact (Correct pair (or_introl Logic.eq_refl) Head).
 - change (foldr (fun pair rest=>if NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches (fst pair) word then snd pair else rest) 0 tail=expected).
   apply IH.
   + move=> p InTail. exact (Correct p (or_intror InTail)).
   + exists witness. split; last exact Match.
     destruct Member as [Same|InTail]; last exact InTail.
     subst witness. by rewrite Head in Match.
Qed.
Theorem csr_class op word : List.In op operations -> pattern op word -> NutProof.DUTClassBitPatternTags.DUTClassBitPatternTags.decode false word=4.
Proof.
 move=> Class Pattern. unfold NutProof.DUTClassBitPatternTags.DUTClassBitPatternTags.decode. apply fold_unique.
 - move=> pair Member Match. exact (matched_class op word pair Class Pattern Member Match).
 - exists (selected op). split.
   + exact (OriginalX0Assertion.nth_list_member _ _ _ _ (selected_bound op Class)).
   + rewrite normalized_match (selected_mask op Class) (selected_literal op Class). exact Pattern.
Qed.
Print Assumptions csr_class.
End CSRRegisterSourceKindDecode.
