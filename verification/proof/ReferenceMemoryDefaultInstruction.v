From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require ReferenceMemoryWidthFromMask ReferenceMemoryInstructionView DecoderMaskMismatchProjection ReferenceMemoryWidthByClass ReferenceMemoryValidWidth.
Module ReferenceMemoryDefaultInstruction.
Lemma default_masks n:(n = 0 \/ n = 19) ->all(fun r=> ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r != andB(from_nat 32 n)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r))ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors=true.
Proof. move=>[Eq|Eq];subst n;vm_compute;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem default_class_guards_zero n:(n = 0 \/ n = 19) ->Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 32 n ->
 forall r,List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors ->is_zero(Store.acc(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> Default Word r Member.
 have Facts:=(proj1(List.Forall_forall _ _)ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors_facts)r Member.
 have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _(default_masks n Default)Member.
 have SourceType:TE.vtyp(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_id r)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32.
 { rewrite(@ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_identifier r Facts). exact(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view). }
 have Low:low 32(from_nat 32 n)=from_nat 32 n.
 { have Same:=low_size(from_nat 32 n). by rewrite size_from_nat in Same. }
 have Known:low 32(Store.acc(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 32 n by rewrite(@ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_identifier r Facts)Word Low.
 have Bad:low 32(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r) != andB(from_nat 32 n)(low 32(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)).
 { rewrite(@ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_low r Facts)(@ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_low r Facts). exact Different. }
 have Compare:=DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_id r)(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.guard_id r)(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_id r)32 32(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_width r)(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_bits r)(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_width r)(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_bits r)(from_nat 32 n)
 (erefl true)(@ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_bound r Facts)(@ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_size r Facts)(@ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_bound r Facts)(@ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_size r Facts)SourceType(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.mask_equation view r Member)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.compare_equation view r Member)Known Bad.
 have Class:=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.compare_false_class_false view r Member Compare. by rewrite Class.
Qed.
Theorem default_widths_zero n:(n = 0 \/ n = 19) ->Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 32 n ->
 Store.acc 9119%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0 /\ Store.acc 9135%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0.
Proof.
 move=> Default Word.
 have Zero:=default_class_guards_zero n Default Word.
 have Excluded:forall target,ReferenceMemoryWidthByClass.ReferenceMemoryWidthByClass.excluded_other_widths target(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { move=> target guard width Member Different. rewrite -ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.guard_width_table in Member.
   apply List.in_map_iff in Member as[r[Equal RM]]. have Guard:=f_equal(@fst VarOrder.T nat)Equal. cbn in Guard.
   have Empty:=Zero r RM. by rewrite Guard in Empty. }
 have[W8 R8]:=ReferenceMemoryWidthByClass.ReferenceMemoryWidthByClass.widths_range 8(ActualRegisterLane.ActualRegisterLane.lane_store view)(or_introl(erefl _))(Excluded 8).
 have[W16 R16]:=ReferenceMemoryWidthByClass.ReferenceMemoryWidthByClass.widths_range 16(ActualRegisterLane.ActualRegisterLane.lane_store view)(or_intror(or_introl(erefl _)))(Excluded 16).
 have Write:ReferenceStoreWidthView.ReferenceStoreWidthView.value_9119(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0.
 { destruct W8 as[ZeroWrite|Eight];first exact ZeroWrite. destruct W16 as[ZeroWrite|Sixteen];first exact ZeroWrite.
   rewrite Eight in Sixteen. discriminate Sixteen. }
 have Read:ReferenceLoadWidthView.ReferenceLoadWidthView.value_9135(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0.
 { destruct R8 as[ZeroRead|Eight];first exact ZeroRead. destruct R16 as[ZeroRead|Sixteen];first exact ZeroRead.
   rewrite Eight in Sixteen. discriminate Sixteen. }
 have[_[WS WP]]:=ReferenceStoreWidthView.ReferenceStoreWidthView.field_9119 view.
 have[_[RS RP]]:=ReferenceLoadWidthView.ReferenceLoadWidthView.field_9135 view.
 have WL:=low_size(Store.acc 9119%num(ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite WS in WL.
 have RL:=low_size(Store.acc 9135%num(ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite RS in RL.
 rewrite WL in WP. rewrite RL in RP. split;[rewrite WP;exact Write|rewrite RP;exact Read].
Qed.
Theorem default_memory_inactive n:(n = 0 \/ n = 19) ->Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 32 n ->
 is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\ is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> Default Word. have[Write Read]:=default_widths_zero n Default Word.
 split.
 - rewrite(ReferenceMemoryValidWidth.ReferenceMemoryValidWidth.write_valid_width_zero_equal view)Write. reflexivity.
 - rewrite(ReferenceMemoryValidWidth.ReferenceMemoryValidWidth.read_valid_width_zero_equal view)Read. reflexivity.
Qed.
End Actual.
Print Assumptions default_memory_inactive.
End ReferenceMemoryDefaultInstruction.
