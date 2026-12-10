From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTRVCImmediatePriority DUTRVCInputConditions.
Module DUTRVCImmediateBitPatterns.
Definition tags : seq nat := [::14;6;7;4;5;16;12;12;10;13;11;10;10;10;16;16;16;16;16;16;8;9;9;10;0;1;16;16;15;16;16;2;3].
Definition pairs second := zip (DUTRVCMaskConditions.DUTRVCMaskConditions.entries second) tags.
Definition signal_rows second := map (fun pair=>(DUTRVCMaskConditions.DUTRVCMaskConditions.condition_node pair.1,pair.2)) (pairs second).
Definition decode second word := foldr (fun pair rest=>if DUTRVCMaskConditions.DUTRVCMaskConditions.matches pair.1 word then pair.2 else rest) 16 (pairs second).
Lemma lane_independent second word : decode second word=decode false word.
Proof. destruct second; reflexivity. Qed.
Lemma rows_0 : DUTRVCImmediatePriority.DUTRVCImmediatePriority.rows0=signal_rows false.
Proof. reflexivity. Qed.
Lemma rows_1 : DUTRVCImmediatePriority.DUTRVCImmediatePriority.rows1=signal_rows true.
Proof. reflexivity. Qed.
Lemma zip_left {A B:Type} (xs:seq A) (ys:seq B) a b : List.In (a,b) (zip xs ys) -> List.In a xs.
Proof.
 elim:xs ys=>[|x xs IH] [|y ys]; simpl; try contradiction.
 intros [Equal|Member].
 - inversion Equal. left. reflexivity.
 - right. exact (IH ys Member).
Qed.
Lemma priority_matches pairs store word :
 (forall e tag,List.In (e,tag) pairs -> Store.acc (DUTRVCMaskConditions.DUTRVCMaskConditions.condition_node e) store=[::DUTRVCMaskConditions.DUTRVCMaskConditions.matches e word]) ->
 DUTRVCImmediatePriority.DUTRVCImmediatePriority.priority (map (fun pair=>(DUTRVCMaskConditions.DUTRVCMaskConditions.condition_node pair.1,pair.2)) pairs) store=
 foldr (fun pair rest=>if DUTRVCMaskConditions.DUTRVCMaskConditions.matches pair.1 word then pair.2 else rest) 16 pairs.
Proof.
 elim:pairs=>[|[e tag] tail IH]; first reflexivity.
 intro Conditions.
 have Head:=Conditions e tag (or_introl Logic.eq_refl).
 have Rest:(forall e' tag',List.In (e',tag') tail -> Store.acc (DUTRVCMaskConditions.DUTRVCMaskConditions.condition_node e') store=[::DUTRVCMaskConditions.DUTRVCMaskConditions.matches e' word]).
 { intros e' tag' Member. exact (Conditions e' tag' (or_intror Member)). }
 change ((if is_zero (Store.acc (DUTRVCMaskConditions.DUTRVCMaskConditions.condition_node e) store) then DUTRVCImmediatePriority.DUTRVCImmediatePriority.priority (map (fun pair=>(DUTRVCMaskConditions.DUTRVCMaskConditions.condition_node pair.1,pair.2)) tail) store else tag)=
 (if DUTRVCMaskConditions.DUTRVCMaskConditions.matches e word then tag else foldr (fun pair rest=>if DUTRVCMaskConditions.DUTRVCMaskConditions.matches pair.1 word then pair.2 else rest) 16 tail)).
 rewrite Head (IH Rest). destruct (DUTRVCMaskConditions.DUTRVCMaskConditions.matches e word); reflexivity.
Qed.
Lemma actual_priority {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 DUTRVCImmediatePriority.DUTRVCImmediatePriority.priority (signal_rows second) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 decode second (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 apply priority_matches. intros e tag Member.
 apply DUTRVCInputConditions.DUTRVCInputConditions.actual_input_condition.
 exact (zip_left _ _ _ _ Member).
Qed.
Definition tag_id second : VarOrder.T := if second then (48693%num) else (50078%num).
Theorem actual_instruction_tag {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 Store.acc (tag_id second) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 from_nat 5 (decode false (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) (ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 destruct second; unfold tag_id.
 - rewrite (DUTRVCImmediatePriority.DUTRVCImmediatePriority.actual_tag_1 view) rows_1 (actual_priority view true) lane_independent. reflexivity.
 - rewrite (DUTRVCImmediatePriority.DUTRVCImmediatePriority.actual_tag_0 view) rows_0 (actual_priority view false). reflexivity.
Qed.
Print Assumptions actual_instruction_tag.
End DUTRVCImmediateBitPatterns.
