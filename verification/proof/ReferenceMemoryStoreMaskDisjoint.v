From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require ReferenceMemoryInstructionRowsBindings ReferenceMemoryInstructionView DecoderMaskMismatchProjection DecoderMaskDisjoint BooleanNodeZero ReferenceMemoryValidWidth.
Module ReferenceMemoryStoreMaskDisjoint.
Module B:=ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.
Module D:=DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module N:=LoFormalNodeEquations.LoFormalNodeEquations.
Definition dut_mask d := zext(32-D.mask_width d)(D.mask_bits d).
Definition dut_literal d := zext(32-D.literal_width d)(D.literal_bits d).
Definition ref_mask r := zext(32-B.mask_width r)(B.mask_bits r).
Definition ref_literal r := zext(32-B.literal_width r)(B.literal_bits r).
From NutProof Require ReferenceMemoryWidthFromMask.
Definition source_word {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.source_word view.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem disjoint_guard_zero d r : List.In d D.selectors -> List.In r B.selectors ->
 andB(dut_literal d)(ref_mask r) != andB(ref_literal r)(dut_mask d) ->
 andB(source_word view)(dut_mask d)=dut_literal d ->
 is_zero(Store.acc(B.class_guard r)(L.lane_store view))=true.
Proof.
 intros DM RM DisjointMasks Match.
 have DF:=(proj1(List.Forall_forall _ _) D.selectors_facts) d DM.
 have RF:=(proj1(List.Forall_forall _ _) B.selectors_facts) r RM.
 have DMaskSize:size(dut_mask d)=32.
 { by rewrite /dut_mask size_zext (@D.mask_size d DF) (subnKC (@D.mask_bound32 d DF)). }
 have DLiteralSize:size(dut_literal d)=32.
 { by rewrite /dut_literal size_zext (@D.literal_size d DF) (subnKC (@D.literal_bound32 d DF)). }
 have RMaskSize:size(ref_mask r)=32 by exact(@B.mask_padded_size r RF).
 have DLiteralLow:=low_size(dut_literal d). rewrite DLiteralSize in DLiteralLow.
 have Projected:=f_equal(low 32) Match. rewrite DLiteralLow in Projected.
 have Selected:dut_literal d == low 32(andB(source_word view)(dut_mask d)).
 { apply/eqP. symmetry. exact Projected. }
 have Disjoint:=DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 32 (source_word view) (dut_mask d)(ref_mask r)(dut_literal d)(ref_literal r)
 DMaskSize RMaskSize DisjointMasks Selected.
 have ProductSize:size(andB(source_word view)(ref_mask r))=32.
 { by rewrite size_andB /source_word /ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.source_word size_low RMaskSize maxnn. }
 have ProductLow:=low_size(andB(source_word view)(ref_mask r)). rewrite ProductSize in ProductLow.
 rewrite ProductLow in Disjoint.
 have Bad:low 32(ref_literal r) != andB(source_word view)(low 32(ref_mask r)).
 { rewrite (@B.literal_low r RF) (@B.mask_low r RF). exact Disjoint. }
 have SourceType:TE.vtyp(B.source_id r)(V.view_types view)=Fuint 32.
 { rewrite (@B.source_identifier r RF). exact(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view). }
 have Known:low 32(Store.acc(B.source_id r)(L.lane_store view))=source_word view by rewrite (@B.source_identifier r RF).
 have FalseCompare:=DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::](V.view_types view)(L.lane_store view)
 (B.mask_id r)(B.guard_id r)(B.source_id r) 32 32 (B.mask_width r)(B.mask_bits r)(B.literal_width r)(B.literal_bits r) (source_word view)
 Logic.eq_refl (@B.mask_bound r RF)(@B.mask_size r RF)(@B.literal_bound r RF)(@B.literal_size r RF) SourceType (ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.mask_equation view r RM)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.compare_equation view r RM) Known Bad.
 have FalseClass:=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.compare_false_class_false view r RM FalseCompare.
 by rewrite FalseClass.
Qed.
End Actual.
Print Assumptions disjoint_guard_zero.
End ReferenceMemoryStoreMaskDisjoint.
