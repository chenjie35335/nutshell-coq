From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceMemoryWidthFromMask DecoderMaskSelectedLow.
Module ReferenceMemoryForwardValidMask.




Section Edge.
Context {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view.
Theorem actual_mask_guard r : List.In r NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors ->
 andB (low 32 (Store.acc 14936%num store)) (NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)=NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r ->
 Store.acc (NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.guard_id r) store=[::true].
Proof.
 move=> Member Match.
 have Facts:=(proj1(List.Forall_forall _ _) NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors_facts) r Member.
 have SourceType:TE.vtyp(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_id r)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32.
 { rewrite (@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_identifier r Facts). exact(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view). }
 have Pattern:andB(low 32(Store.acc(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_id r) store))(NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)=NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r.
 { by rewrite (@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_identifier r Facts). }
 exact (DecoderMaskSelectedLow.DecoderMaskSelectedLow.guard_from_mask_low choices phase [::]
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) store (NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_id r) (NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.guard_id r) (NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_id r)
 32 (NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_width r) (NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_bits r) (NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_width r) (NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_bits r)
 (@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_bound r Facts) (@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_size r Facts) (@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_bound r Facts) (@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_size r Facts)
 SourceType (NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.mask_equation view r Member) (NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.compare_equation view r Member) Pattern).
Qed.
Theorem actual_class_without_partner r : List.In r NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors -> NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.partner r=None ->
 andB (low 32(Store.acc 14936%num store))(NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)=NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r ->
 Store.acc (NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r) store=[::true].
Proof.
 move=> Member Partner Pattern.
 have Facts:=(proj1(List.Forall_forall _ _) NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors_facts) r Member.
 have Shape:=@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_shape r Facts. rewrite Partner in Shape.
 rewrite Shape. exact (actual_mask_guard r Member Pattern).
Qed.
End Edge.
Print Assumptions actual_mask_guard.
Print Assumptions actual_class_without_partner.
End ReferenceMemoryForwardValidMask.
