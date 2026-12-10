From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceMemoryWidthFromMask DecoderMaskSelectedLow.
Module ReferenceMemoryForwardValidMask.
Module B:=ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.
Module W:=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Section Edge.
Context {choices phase previous inputs states} (view:V.edge_view choices phase previous inputs states).
Let store:=A.lane_store view.
Theorem actual_mask_guard r : List.In r B.selectors ->
 andB (low 32 (Store.acc 14936%num store)) (W.ref_mask r)=W.ref_literal r ->
 Store.acc (B.guard_id r) store=[::true].
Proof.
 move=> Member Match.
 have Facts:=(proj1(List.Forall_forall _ _) B.selectors_facts) r Member.
 have SourceType:TE.vtyp(B.source_id r)(V.view_types view)=Fuint 32.
 { rewrite (@B.source_identifier r Facts). exact(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view). }
 have Pattern:andB(low 32(Store.acc(B.source_id r) store))(W.ref_mask r)=W.ref_literal r.
 { by rewrite (@B.source_identifier r Facts). }
 exact (DecoderMaskSelectedLow.DecoderMaskSelectedLow.guard_from_mask_low choices phase [::]
 (V.view_types view) store (B.mask_id r) (B.guard_id r) (B.source_id r)
 32 (B.mask_width r) (B.mask_bits r) (B.literal_width r) (B.literal_bits r)
 (@B.mask_bound r Facts) (@B.mask_size r Facts) (@B.literal_bound r Facts) (@B.literal_size r Facts)
 SourceType (W.mask_equation view r Member) (W.compare_equation view r Member) Pattern).
Qed.
Theorem actual_class_without_partner r : List.In r B.selectors -> B.partner r=None ->
 andB (low 32(Store.acc 14936%num store))(W.ref_mask r)=W.ref_literal r ->
 Store.acc (B.class_guard r) store=[::true].
Proof.
 move=> Member Partner Pattern.
 have Facts:=(proj1(List.Forall_forall _ _) B.selectors_facts) r Member.
 have Shape:=@B.class_shape r Facts. rewrite Partner in Shape.
 rewrite Shape. exact (actual_mask_guard r Member Pattern).
Qed.
End Edge.
Print Assumptions actual_mask_guard.
Print Assumptions actual_class_without_partner.
End ReferenceMemoryForwardValidMask.
