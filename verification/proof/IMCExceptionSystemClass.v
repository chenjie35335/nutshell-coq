From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTClassMaskConditions DUTClassBitPatternTags DUTMemoryFunctionSelection DUTClassInputConditions.
From NutProof Require RVCInstructionPatterns DecoderMaskProjection DecoderMaskDisjoint DUTBitwiseFunctionSelection ParameterizedRFTransitionCone.
From NutProof Require DUTFUPriorityLane0 DUTFunctionPriorityLane0 DUTLSUExceptionCaptureLegal DUTDecodedInstructionSources.

Module IMCExceptionSystemClass.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Definition default_entry := DUTClassMaskConditions.DUTClassMaskConditions.Entry 0%num 0%num 0 [::] 0 [::].
Definition entry n := nth default_entry (DUTClassMaskConditions.DUTClassMaskConditions.entries false) n.
Definition mask n := zext (64-DUTClassMaskConditions.DUTClassMaskConditions.mask_width (entry n)) (DUTClassMaskConditions.DUTClassMaskConditions.mask_word (entry n)).
Definition lit n := zext (64-DUTClassMaskConditions.DUTClassMaskConditions.literal_width (entry n)) (DUTClassMaskConditions.DUTClassMaskConditions.literal_word (entry n)).
Definition matches n word := lit n == low 64 (andB word (mask n)).
Definition selected n word := n<124 /\ matches n word=true /\
 (forall m, m<n -> matches m word=false).
Definition different n m := andB (lit n) (mask m) != andB (lit m) (mask n).

Lemma match_entry n word : DUTClassMaskConditions.DUTClassMaskConditions.matches (entry n) word=matches n word.
Proof. by rewrite /DUTClassMaskConditions.DUTClassMaskConditions.matches ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. Qed.
Lemma widths : all (fun n=>size (mask n)== 64) (iota 0 124)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma width n : n<124 -> size (mask n)= 64.
Proof. move=> Bound. exact (eqP (allP widths n ltac:(by rewrite mem_iota))). Qed.
Lemma prior n m word : n<124 -> m<n -> different n m -> matches n word -> matches m word=false.
Proof.
 move=> Bound Earlier Diff Match.
 exact (negbTE (DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches
   64 word (mask n) (mask m) (lit n) (lit m)
   (width n Bound) (width m (ltn_trans Earlier Bound)) Diff Match)).
Qed.

(* All prior 32-bit decoder rows are incompatible. The all-zero row
   at index 63 is the reason compressed row 0 is excluded here. *)
Lemma first64 : all (fun r=>all (different (64+r)) (iota 0 64)) (iota 1 32)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma compressed_fields : all (fun r=>
 (mask (64+r)==RVCInstructionPatterns.RVCInstructionPatterns.mask (RVCInstructionPatterns.RVCInstructionPatterns.at_pattern r)) && (lit (64+r)==RVCInstructionPatterns.RVCInstructionPatterns.literal (RVCInstructionPatterns.RVCInstructionPatterns.at_pattern r))) (iota 0 33)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma compressed_match r word : r<33 -> matches (64+r) word=RVCInstructionPatterns.RVCInstructionPatterns.matches r word.
Proof.
 move=> Bound. have /andP [/eqP A /eqP B] := allP compressed_fields r ltac:(by rewrite mem_iota).
 by rewrite /matches A B.
Qed.
Theorem compressed r word : 0<r -> r<33 -> RVCInstructionPatterns.RVCInstructionPatterns.class_guard r word -> selected (64+r) word.
Proof.
 move=> First Last Guard.
 have Bound : 64+r<124.
 { change (64+r<64+60). rewrite ltn_add2l. exact (ltn_trans Last (Logic.eq_refl true : 33<60)). }
 have Match : matches (64+r) word by rewrite (compressed_match r word Last);exact (proj1 (andP Guard)).
 split; first exact Bound. split; first exact Match.
 move=> m Less. case: (ltnP m 64)=> Earlier.
 - have Check := allP first64 r ltac:(rewrite mem_iota; apply/andP;by split).
   exact (prior _ _ _ Bound Less (allP Check m ltac:(by rewrite mem_iota)) Match).
 - have Sum : 64+(m-64)=m by rewrite addnC subnK.
   rewrite -Sum in Less. rewrite ltn_add2l in Less.
   rewrite -Sum (compressed_match _ word (ltn_trans Less Last)).
   exact (negbTE (RVCInstructionPatterns.RVCInstructionPatterns.earlier_false r _ word Last Less Guard)).
Qed.

Theorem compressed_guard word : low 16 word=from_N 16 36866 -> RVCInstructionPatterns.RVCInstructionPatterns.class_guard 28 word.
Proof.
 move=> Equal.
 unfold RVCInstructionPatterns.RVCInstructionPatterns.class_guard,RVCInstructionPatterns.RVCInstructionPatterns.matches,RVCInstructionPatterns.RVCInstructionPatterns.exclusion.
 have Mask : RVCInstructionPatterns.RVCInstructionPatterns.mask (RVCInstructionPatterns.RVCInstructionPatterns.at_pattern 28)=zext 48 (ones 16) by reflexivity.
 rewrite Mask DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have Keep : low 64 (zext 48 (ones 16))=zext 48 (ones 16) by reflexivity.
 rewrite Keep (DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 16 48 word (ones 16) (size_ones 16)).
 have One:=andB1 (low 16 word). rewrite size_low in One.
 rewrite One Equal. vm_compute. reflexivity.
Qed.

Theorem compressed_break word : low 16 word=from_N 16 36866 -> selected 92 word.
Proof. move=> Equal. exact (compressed 28 word Logic.eq_refl Logic.eq_refl (compressed_guard _ Equal)). Qed.

Definition system_index (b:bool) := if b then 98 else 97.
Definition system_instruction (b:bool) := if b then from_N 32 1048691 else from_N 32 115.
Theorem ordinary b word : low 32 word=system_instruction b -> selected (system_index b) word.
Proof.
 move=> Equal.
 have Bound : system_index b<124 by destruct b.
 have Match : matches (system_index b) word.
 { have Mask : mask (system_index b)=zext 32 (ones 32) by destruct b.
   rewrite /matches Mask DecoderMaskProjection.DecoderMaskProjection.low_andB.
   have Keep : low 64 (zext 32 (ones 32))=zext 32 (ones 32) by reflexivity.
   rewrite Keep (DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 word (ones 32) (size_ones 32)).
   have One:=andB1 (low 32 word). rewrite size_low in One.
   rewrite One Equal. by destruct b;vm_compute. }
 split; first exact Bound. split; first exact Match.
 move=> m Less.
 have Check : all (different (system_index b)) (iota 0 (system_index b)) by destruct b;vm_compute.
 exact (prior _ _ _ Bound Less (allP Check m ltac:(by rewrite mem_iota)) Match).
Qed.

Definition default_row := DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.Row 0%num 0 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU0.
Definition row n := nth default_row DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table n.
Definition tag n := nth 0 DUTClassBitPatternTags.DUTClassBitPatternTags.tags n.
Lemma table_agreement : all (fun n=>
 (DUTClassMaskConditions.DUTClassMaskConditions.condition_node (entry n)==DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard (row n)) &&
 ((nth (default_entry,0) (DUTClassBitPatternTags.DUTClassBitPatternTags.pairs false) n).2 == tag n)) (iota 0 124)=true.
Proof. vm_compute. reflexivity. Qed.

Lemma picked (A B:Type) (hit:A->bool) (out:A->B) (d:A) (fallback:B) xs n :
 n<size xs -> hit (nth d xs n)=true ->
 (forall m, m<n -> hit (nth d xs m)=false) ->
 foldr (fun x old=>if hit x then out x else old) fallback xs=out (nth d xs n).
Proof.
 elim: xs n=>[|a tail IH] n.
 - move=> Bound. destruct n;discriminate Bound.
 - destruct n as [|n];move=> Bound Match Before.
   + change (hit a=true) in Match. cbn [foldr nth]. by rewrite Match.
   + have Miss : hit a=false := Before 0 Logic.eq_refl.
     cbn [foldr nth]. rewrite Miss. apply (IH n Bound Match).
     move=> m Less. exact (Before m.+1 Less).
Qed.
Lemma class_selection n word : selected n word -> DUTClassBitPatternTags.DUTClassBitPatternTags.decode false word=tag n.
Proof.
 move=> [Bound [Match Before]].
 have Entry m : (nth (default_entry,0) (DUTClassBitPatternTags.DUTClassBitPatternTags.pairs false) m).1=entry m.
 { by rewrite /DUTClassBitPatternTags.DUTClassBitPatternTags.pairs (@nth_zip _ _ default_entry 0 (DUTClassMaskConditions.DUTClassMaskConditions.entries false) DUTClassBitPatternTags.DUTClassBitPatternTags.tags m Logic.eq_refl). }
 have Pair := allP table_agreement n ltac:(by rewrite mem_iota).
 rewrite /DUTClassBitPatternTags.DUTClassBitPatternTags.decode -(eqP (proj2 (andP Pair))).
 apply (picked _ _ (fun x:DUTClassMaskConditions.DUTClassMaskConditions.entry*nat=>DUTClassMaskConditions.DUTClassMaskConditions.matches x.1 word) (fun x:DUTClassMaskConditions.DUTClassMaskConditions.entry*nat=>x.2) (default_entry,0) 0 (DUTClassBitPatternTags.DUTClassBitPatternTags.pairs false) n Bound).
 - by rewrite Entry match_entry.
 - move=> m Less. by rewrite Entry match_entry Before.
Qed.

Lemma seq_nth_in (A:Type) (d:A) xs n : n<size xs -> List.In (nth d xs n) xs.
Proof.
 elim:xs n=>[|a tail IH] n.
 - move=> Bound. destruct n;discriminate Bound.
 - destruct n as [|n];move=> Bound.
   + left. reflexivity.
   + right. exact (IH n Bound).
Qed.

Definition signal s (r:DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.row) := ~~is_zero (Store.acc (DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r) s).
Lemma functions xs s : DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_fold xs s =
 foldr (fun r old=>if signal s r then from_nat 7 (DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_tag r) else old) (from_nat 7 0) xs.
Proof. elim: xs=>[|a xs IH] //=. rewrite IH /signal. by case: (is_zero _). Qed.
Lemma units xs s : DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_fold xs s =
 foldr (fun r old=>if signal s r then DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_bits (DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r) else old) (DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_bits DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU3) xs.
Proof. elim: xs=>[|a xs IH] //=. rewrite IH /signal. by case: (is_zero _). Qed.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation wires := (lane_store view).
Local Notation insn := (Store.acc 3388%num wires).
Lemma signal_match n : n<124 -> signal wires (row n)=matches n insn.
Proof.
 move=> Bound. have Agree := allP table_agreement n ltac:(by rewrite mem_iota).
 rewrite /signal -(eqP (proj1 (andP Agree))).
 have Eq := DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false (entry n)
   (seq_nth_in _ default_entry (DUTClassMaskConditions.DUTClassMaskConditions.entries false) n Bound).
 rewrite Eq match_entry. change (~~is_zero [::matches n insn]=matches n insn).
 by case: (matches n insn).
Qed.

Theorem actual_decode n : selected n insn ->
 DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50652 wires=from_nat 7 (DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_tag (row n)) /\
 DUTFUPriorityLane0.DUTFUPriorityLane0.value_50655 wires=DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_bits (DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind (row n)).
Proof.
 move=> [Bound [Match Before]].
 have Hit : signal wires (row n)=true by rewrite (signal_match n Bound).
 have Miss m (Less:m<n) : signal wires (row m)=false by rewrite (signal_match m (ltn_trans Less Bound)) Before.
 rewrite DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_table_fold DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_table_fold functions units.
 split.
 - exact (picked _ _ (signal wires) (fun r=>from_nat 7 (DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_tag r)) default_row (from_nat 7 0) DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table n Bound Hit Miss).
 - exact (picked _ _ (signal wires) (fun r=>DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_bits (DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r)) default_row (DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_bits DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU3) DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table n Bound Hit Miss).
Qed.
Theorem clear_illegal n : selected n insn -> tag n != 0 ->
 is_zero (Store.acc 50659%num wires) -> Store.acc 49924%num wires=[::false].
Proof.
 move=> Select Nonzero NoFault.
 have Class : DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false wires=tag n.
 { change ((if is_zero (Store.acc 50659%num wires) then DUTClassBitPatternTags.DUTClassBitPatternTags.decode false insn else 0)=tag n).
   rewrite NoFault. exact (class_selection _ _ Select). }
 have Bound : tag n<16.
 { rewrite -Class. exact (DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_bound false wires). }
 exact (DUTLSUExceptionCaptureLegal.DUTLSUExceptionCaptureLegal.actual_nonzero_class_clear view (tag n) Bound Nonzero Class).
Qed.

Definition hint_rows := [::5;6;8;10;11;12;23;27;30].
Lemma hint_tags : all (fun r=>(0<r) && (r<33) && (tag (64+r)!= 0) &&
 (DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_bits (DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind (row (64+r)))==from_nat 3 0)) hint_rows=true.
Proof. vm_compute. reflexivity. Qed.
Theorem hint_decode r : r \in hint_rows -> RVCInstructionPatterns.RVCInstructionPatterns.class_guard r insn ->
 is_zero (Store.acc 50659%num wires) ->
 Store.acc 49924%num wires=[::false] /\
 DUTFUPriorityLane0.DUTFUPriorityLane0.value_50655 wires=from_nat 3 0.
Proof.
 move=> In Guard NoFault.
 have /andP [/andP [/andP [First Last] Nonzero] /eqP Unit] := allP hint_tags r In.
 have Sel := compressed r insn First Last Guard.
 split; first exact (clear_illegal _ Sel Nonzero NoFault).
 exact (Logic.eq_trans (proj2 (actual_decode _ Sel)) Unit).
Qed.
End Actual.

Print Assumptions compressed_break.
Print Assumptions ordinary.
Print Assumptions actual_decode.
Print Assumptions hint_decode.
End IMCExceptionSystemClass.
