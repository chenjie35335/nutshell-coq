From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTRVCPriorityTags DUTRVCInputConditions.
Module DUTRVCBitPatternTags.
Definition tags0 : seq nat := [::9;6;6;6;6;0;2;2;0;9;0;6;6;6;6;6;6;6;6;6;0;6;6;2;9;9;4;5;0;4;2;9;9].
Definition tags1 : seq nat := [::0;0;0;7;7;0;0;0;0;0;0;0;0;0;7;7;7;7;7;7;0;0;0;0;0;0;0;0;0;0;5;5;5].
Definition tags right := if right then tags1 else tags0.
Definition pairs second right := zip (DUTRVCMaskConditions.DUTRVCMaskConditions.entries second) (tags right).
Definition signal_rows second right := map (fun pair=>(DUTRVCMaskConditions.DUTRVCMaskConditions.condition_node pair.1,pair.2)) (pairs second right).
Definition decode second right word := foldr (fun pair rest=>if DUTRVCMaskConditions.DUTRVCMaskConditions.matches pair.1 word then pair.2 else rest) 0 (pairs second right).
Lemma lane_independent second right word : decode second right word=decode false right word.
Proof. destruct second,right; reflexivity. Qed.
Lemma rows_0 : DUTRVCPriorityTags.DUTRVCPriorityTags.rows0=signal_rows false false.
Proof. reflexivity. Qed.
Lemma rows_1 : DUTRVCPriorityTags.DUTRVCPriorityTags.rows1=signal_rows false true.
Proof. reflexivity. Qed.
Lemma rows_2 : DUTRVCPriorityTags.DUTRVCPriorityTags.rows2=signal_rows true false.
Proof. reflexivity. Qed.
Lemma rows_3 : DUTRVCPriorityTags.DUTRVCPriorityTags.rows3=signal_rows true true.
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
 DUTRVCPriorityTags.DUTRVCPriorityTags.priority (map (fun pair=>(DUTRVCMaskConditions.DUTRVCMaskConditions.condition_node pair.1,pair.2)) pairs) store=
 foldr (fun pair rest=>if DUTRVCMaskConditions.DUTRVCMaskConditions.matches pair.1 word then pair.2 else rest) 0 pairs.
Proof.
 elim:pairs=>[|[e tag] tail IH]; first reflexivity.
 intro Conditions.
 have Head:=Conditions e tag (or_introl Logic.eq_refl).
 have Rest:(forall e' tag',List.In (e',tag') tail -> Store.acc (DUTRVCMaskConditions.DUTRVCMaskConditions.condition_node e') store=[::DUTRVCMaskConditions.DUTRVCMaskConditions.matches e' word]).
 { intros e' tag' Member. exact (Conditions e' tag' (or_intror Member)). }
 change ((if is_zero (Store.acc (DUTRVCMaskConditions.DUTRVCMaskConditions.condition_node e) store) then DUTRVCPriorityTags.DUTRVCPriorityTags.priority (map (fun pair=>(DUTRVCMaskConditions.DUTRVCMaskConditions.condition_node pair.1,pair.2)) tail) store else tag)=
 (if DUTRVCMaskConditions.DUTRVCMaskConditions.matches e word then tag else foldr (fun pair rest=>if DUTRVCMaskConditions.DUTRVCMaskConditions.matches pair.1 word then pair.2 else rest) 0 tail)).
 rewrite Head (IH Rest). destruct (DUTRVCMaskConditions.DUTRVCMaskConditions.matches e word); reflexivity.
Qed.
Lemma actual_priority {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second right :
 DUTRVCPriorityTags.DUTRVCPriorityTags.priority (signal_rows second right) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 decode second right (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 apply priority_matches. intros e tag Member.
 apply DUTRVCInputConditions.DUTRVCInputConditions.actual_input_condition.
 exact (zip_left _ _ _ _ Member).
Qed.
Definition tag_id second right : VarOrder.T := if second then if right then (48947%num) else (48978%num) else if right then (50332%num) else (50363%num).
Theorem actual_instruction_tag {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second right :
 Store.acc (tag_id second right) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 from_nat (if right then 3 else 4) (decode false right (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) (ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 destruct second,right; unfold tag_id.
 - rewrite (DUTRVCPriorityTags.DUTRVCPriorityTags.actual_tags_3 view) rows_3 (actual_priority view true true) lane_independent. reflexivity.
 - rewrite (DUTRVCPriorityTags.DUTRVCPriorityTags.actual_tags_2 view) rows_2 (actual_priority view true false) lane_independent. reflexivity.
 - rewrite (DUTRVCPriorityTags.DUTRVCPriorityTags.actual_tags_1 view) rows_1 (actual_priority view false true). reflexivity.
 - rewrite (DUTRVCPriorityTags.DUTRVCPriorityTags.actual_tags_0 view) rows_0 (actual_priority view false false). reflexivity.
Qed.
Print Assumptions actual_instruction_tag.
End DUTRVCBitPatternTags.
