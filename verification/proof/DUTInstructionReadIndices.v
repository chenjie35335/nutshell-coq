From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTRawDecodedIndices DUTRVCPatternInterpretation RVCDecodeBounds RVCFamilyGuards.
Module DUTInstructionReadIndices.
Definition class_tag := DUTRawDecodedIndices.DUTRawDecodedIndices.class_tag.
Definition rvc_tag second right store := RVCInstructionPatterns.RVCInstructionPatterns.decode right (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) store).
Definition selected1 second store := LoCircuit.LoCircuit.fit (Fuint 5)
 (if SourceKindTableSemantics.SourceKindTableSemantics.pc_source (class_tag second store) then zeros 5 else
 if DUTRawRegisterSource.DUTRawRegisterSource.is_compressed second store then DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded (rvc_tag second false store) (DUTRawRegisterSource.DUTRawRegisterSource.instruction_word second store)
 else extract 19 15 (DUTRawRegisterSource.DUTRawRegisterSource.instruction_word second store)).
Definition selected2 second store := LoCircuit.LoCircuit.fit (Fuint 5)
 (if SourceKindTableSemantics.SourceKindTableSemantics.immediate_source (class_tag second store) then zeros 5 else
 if DUTRawRegisterSource.DUTRawRegisterSource.is_compressed second store then DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded (rvc_tag second true store) (DUTRawRegisterSource.DUTRawRegisterSource.instruction_word second store)
 else extract 24 20 (DUTRawRegisterSource.DUTRawRegisterSource.instruction_word second store)).
Lemma actual_rvc_tag {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second right :
 DUTRawDecodedIndices.DUTRawDecodedIndices.rvc_tag second right (ActualRegisterLane.ActualRegisterLane.lane_store view)=rvc_tag second right (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have Equation:=DUTRVCBitPatternTags.DUTRVCBitPatternTags.actual_instruction_tag view second right.
 rewrite DUTRVCPatternInterpretation.DUTRVCPatternInterpretation.decode_interpretation in Equation.
 have Same:DUTRawDecodedIndices.DUTRawDecodedIndices.rvc_tag second right (ActualRegisterLane.ActualRegisterLane.lane_store view)=to_nat (Store.acc (DUTRVCBitPatternTags.DUTRVCBitPatternTags.tag_id second right) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { destruct second,right; reflexivity. }
 rewrite Same Equation (@to_nat_from_nat_bounded _ _ (RVCDecodeBounds.RVCDecodeBounds.decode_bound right _)). reflexivity.
Qed.
Theorem actual_selection {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second :
 DUTRawRegisterSource.DUTRawRegisterSource.selected1 second (ActualRegisterLane.ActualRegisterLane.lane_store view)=selected1 second (ActualRegisterLane.ActualRegisterLane.lane_store view) /\
 DUTRawRegisterSource.DUTRawRegisterSource.selected2 second (ActualRegisterLane.ActualRegisterLane.lane_store view)=selected2 second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [Left Right]:=DUTRawDecodedIndices.DUTRawDecodedIndices.actual_selection view second.
 rewrite Left Right. unfold DUTRawDecodedIndices.DUTRawDecodedIndices.selected1,DUTRawDecodedIndices.DUTRawDecodedIndices.selected2,selected1,selected2.
 rewrite (actual_rvc_tag view second false) (actual_rvc_tag view second true). split; reflexivity.
Qed.
Theorem actual_family_tag {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second right family :
 RVCFamilyGuards.RVCFamilyGuards.guard family (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) (ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 DUTRawDecodedIndices.DUTRawDecodedIndices.rvc_tag second right (ActualRegisterLane.ActualRegisterLane.lane_store view)=RVCInstructionPatterns.RVCInstructionPatterns.tag right (RVCFamilyGuards.RVCFamilyGuards.row family).
Proof.
 intro Guard. rewrite (actual_rvc_tag view second right). unfold rvc_tag. exact (RVCFamilyGuards.RVCFamilyGuards.family_selects_tag family _ right Guard).
Qed.
Print Assumptions actual_selection.
Print Assumptions actual_family_tag.
End DUTInstructionReadIndices.
