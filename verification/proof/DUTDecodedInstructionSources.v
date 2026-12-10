From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTInstructionReadIndices DUTClassBitPatternTags PriorityFoldBounds.
Module DUTDecodedInstructionSources.
Definition class_tag := DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class.
Definition rvc_tag := DUTInstructionReadIndices.DUTInstructionReadIndices.rvc_tag.
Definition selected1 second store := LoCircuit.LoCircuit.fit (Fuint 5)
 (if SourceKindTableSemantics.SourceKindTableSemantics.pc_source (class_tag second store) then zeros 5 else
 if DUTRawRegisterSource.DUTRawRegisterSource.is_compressed second store then DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded (rvc_tag second false store) (DUTRawRegisterSource.DUTRawRegisterSource.instruction_word second store)
 else extract 19 15 (DUTRawRegisterSource.DUTRawRegisterSource.instruction_word second store)).
Definition selected2 second store := LoCircuit.LoCircuit.fit (Fuint 5)
 (if SourceKindTableSemantics.SourceKindTableSemantics.immediate_source (class_tag second store) then zeros 5 else
 if DUTRawRegisterSource.DUTRawRegisterSource.is_compressed second store then DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded (rvc_tag second true store) (DUTRawRegisterSource.DUTRawRegisterSource.instruction_word second store)
 else extract 24 20 (DUTRawRegisterSource.DUTRawRegisterSource.instruction_word second store)).
Lemma decoded_class_bound word : DUTClassBitPatternTags.DUTClassBitPatternTags.decode false word<16.
Proof.
 unfold DUTClassBitPatternTags.DUTClassBitPatternTags.decode. apply PriorityFoldBounds.PriorityFoldBounds.fold_bounded.
 - vm_compute. reflexivity.
 - reflexivity.
Qed.
Lemma class_bound second store : class_tag second store<16.
Proof.
 unfold class_tag,DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class.
 destruct (is_zero (Store.acc (DUTClassBitPatternTags.DUTClassBitPatternTags.fault_id second) store)); [apply decoded_class_bound|reflexivity].
Qed.
Lemma actual_class_tag {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 DUTInstructionReadIndices.DUTInstructionReadIndices.class_tag second (ActualRegisterLane.ActualRegisterLane.lane_store view)=class_tag second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have Equation:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view second.
 have Same:DUTInstructionReadIndices.DUTInstructionReadIndices.class_tag second (ActualRegisterLane.ActualRegisterLane.lane_store view)=to_nat (Store.acc (DUTClassBitPatternTags.DUTClassBitPatternTags.class_id second) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { destruct second; reflexivity. }
 rewrite Same Equation (@to_nat_from_nat_bounded 4 _ (class_bound second _)). reflexivity.
Qed.
Theorem selection_transport {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 DUTInstructionReadIndices.DUTInstructionReadIndices.selected1 second (ActualRegisterLane.ActualRegisterLane.lane_store view)=selected1 second (ActualRegisterLane.ActualRegisterLane.lane_store view) /\
 DUTInstructionReadIndices.DUTInstructionReadIndices.selected2 second (ActualRegisterLane.ActualRegisterLane.lane_store view)=selected2 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 unfold DUTInstructionReadIndices.DUTInstructionReadIndices.selected1,DUTInstructionReadIndices.DUTInstructionReadIndices.selected2,selected1,selected2.
 rewrite (actual_class_tag view second). split; reflexivity.
Qed.
Theorem actual_selection {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 DUTRawRegisterSource.DUTRawRegisterSource.selected1 second (ActualRegisterLane.ActualRegisterLane.lane_store view)=selected1 second (ActualRegisterLane.ActualRegisterLane.lane_store view) /\
 DUTRawRegisterSource.DUTRawRegisterSource.selected2 second (ActualRegisterLane.ActualRegisterLane.lane_store view)=selected2 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [Left Right]:=DUTInstructionReadIndices.DUTInstructionReadIndices.actual_selection view second.
 rewrite Left Right. exact (selection_transport view second).
Qed.
Print Assumptions actual_selection.
End DUTDecodedInstructionSources.
