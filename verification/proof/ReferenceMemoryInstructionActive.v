From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require ReferenceMemoryWidthFromMask ReferenceMemoryInstructionView ReferenceMemoryValidWidth.
Module ReferenceMemoryInstructionActive.




Definition empty_words : seq bits := [::from_nat 32 0;from_nat 32 19].
Lemma empty_sizes : all(fun word=>size word == 32) empty_words=true.
Proof. vm_compute. reflexivity. Qed.
Lemma empty_mismatches : all(fun r=>all(fun word=>
 ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r !=
 andB word(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)) empty_words) NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors=true.
Proof. vm_compute. reflexivity. Qed.
Lemma two_ranges_zero word :
 (word=from_nat 7 0 \/ word=from_nat 7 8) ->
 (word=from_nat 7 0 \/ word=from_nat 7 16) ->word=from_nat 7 0.
Proof.
 intros [Zero|Eight] [Zero2|Sixteen];try assumption.
 exfalso. rewrite Eight in Sixteen. discriminate Sixteen.
Qed.
Section Actual.
Context {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma empty_class_zero r word : List.In r NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors -> List.In word empty_words ->
 Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=word ->
 is_zero(Store.acc(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 intros RM WordMember Word.
 have RF:=(proj1(List.Forall_forall _ _) NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors_facts) r RM.
 have /eqP WordSize:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ empty_sizes WordMember.
 have LowWord:=low_size word. rewrite WordSize in LowWord.
 have Row:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ empty_mismatches RM.
 have Different:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Row WordMember.
 have Bad:low 32(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r) !=
 andB word(low 32(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)).
 { rewrite (@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_low r RF) (@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_low r RF). exact Different. }
 have SourceType:TE.vtyp(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_id r)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32.
 { rewrite (@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_identifier r RF). exact(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view). }
 have Known:low 32(Store.acc(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_id r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=word by rewrite (@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_identifier r RF) Word LowWord.
 have FalseCompare:=DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)
 (NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_id r)(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.guard_id r)(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_id r) 32 32 (NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_width r)(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_bits r)(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_width r)(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_bits r) word
 Logic.eq_refl (@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_bound r RF)(@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_size r RF)(@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_bound r RF)(@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_size r RF) SourceType
 (ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.mask_equation view r RM)
 (ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.compare_equation view r RM) Known Bad.
 have FalseClass:=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.compare_false_class_false view r RM FalseCompare.
 by rewrite FalseClass.
Qed.
Theorem empty_instruction_width_zero : List.In(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) empty_words ->
 Store.acc 9119%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0 /\
 Store.acc 9135%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0.
Proof.
 intros WordMember.
 have ClassZero guard width : List.In(guard,width) ReferenceMemoryWidthByClass.ReferenceMemoryWidthByClass.guard_widths ->
 is_zero(Store.acc guard(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { intros Member. rewrite -NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.guard_width_table in Member.
   apply List.in_map_iff in Member as [r [Equal RM]].
   have Guard:=f_equal (@fst VarOrder.T nat) Equal. cbn in Guard.
   have Zero:=empty_class_zero r (Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) RM WordMember Logic.eq_refl.
   by rewrite Guard in Zero. }
 have E8:ReferenceMemoryWidthByClass.ReferenceMemoryWidthByClass.excluded_other_widths 8 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
 { intros guard width Member _. exact(ClassZero guard width Member). }
 have E16:ReferenceMemoryWidthByClass.ReferenceMemoryWidthByClass.excluded_other_widths 16 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
 { intros guard width Member _. exact(ClassZero guard width Member). }
 have [W8 R8]:=ReferenceMemoryWidthByClass.ReferenceMemoryWidthByClass.widths_range 8 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (or_introl Logic.eq_refl) E8.
 have [W16 R16]:=ReferenceMemoryWidthByClass.ReferenceMemoryWidthByClass.widths_range 16 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (or_intror(or_introl Logic.eq_refl)) E16.
 have WZero:=two_ranges_zero _ W8 W16. have RZero:=two_ranges_zero _ R8 R16.
 have [_ [WS WP]]:=ReferenceStoreWidthView.ReferenceStoreWidthView.field_9119 view.
 have [_ [RS RP]]:=ReferenceLoadWidthView.ReferenceLoadWidthView.field_9135 view.
 have WL:=low_size(Store.acc 9119%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite WS in WL.
 have RL:=low_size(Store.acc 9135%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite RS in RL.
 rewrite WL in WP. rewrite RL in RP.
 split;[rewrite WP;exact WZero|rewrite RP;exact RZero].
Qed.
Theorem empty_instruction_invalid : List.In(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) empty_words ->
 is_zero(Store.acc 8774%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 is_zero(Store.acc 8781%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 intros Member. have [Write Read]:=empty_instruction_width_zero Member.
 split.
 - by rewrite (ReferenceMemoryValidWidth.ReferenceMemoryValidWidth.write_valid_width_zero_equal view) Write.
 - by rewrite (ReferenceMemoryValidWidth.ReferenceMemoryValidWidth.read_valid_width_zero_equal view) Read.
Qed.
Theorem memory_valid_not_empty :
 (is_zero(Store.acc 8774%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false \/ is_zero(Store.acc 8781%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false) ->
 ~List.In(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) empty_words.
Proof.
 intros Valid Member. have [Write Read]:=empty_instruction_invalid Member.
 destruct Valid as [Active|Active];[rewrite Write in Active|rewrite Read in Active];discriminate Active.
Qed.
Theorem memory_valid_instruction_input :
 (is_zero(Store.acc 8774%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false \/ is_zero(Store.acc 8781%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false) ->
 Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 32(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Valid. have NotEmpty:=memory_valid_not_empty Valid.
 have Shape:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view.
 case Enabled:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - exfalso. apply NotEmpty. rewrite Shape Enabled. cbn[empty_words List.In];tauto.
 - case Original:(is_zero(Store.acc 41233%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
   + exfalso. apply NotEmpty. rewrite Shape Enabled Original. cbn[empty_words List.In];tauto.
   + by rewrite Shape Enabled Original.
Qed.
End Actual.
Print Assumptions empty_instruction_invalid.
Print Assumptions memory_valid_instruction_input.
End ReferenceMemoryInstructionActive.
