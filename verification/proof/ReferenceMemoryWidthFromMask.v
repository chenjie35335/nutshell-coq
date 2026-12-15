From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require ReferenceMemoryInstructionRowsBindings ReferenceMemoryInstructionView DecoderMaskMismatchProjection DecoderMaskDisjoint BooleanNodeZero ReferenceMemoryValidWidth.
Module ReferenceMemoryWidthFromMask.





Definition dut_mask d := zext(32-NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_width d)(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_bits d).
Definition dut_literal d := zext(32-NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_width d)(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_bits d).
Definition ref_mask r := zext(32-NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_width r)(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_bits r).
Definition ref_literal r := zext(32-NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_width r)(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_bits r).
Lemma different_width_masks d r : List.In d NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors -> List.In r NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors ->
 NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.reference_width r <> NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width d ->
 andB(dut_literal d)(ref_mask r) != andB(ref_literal r)(dut_mask d).
Proof.
 intros DM RM Different.
 have Row:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.compatibility DM.
 have Check:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Row RM.
 unfold NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.compatible in Check.
 move/orP:Check=>[/eqP Equal|Disjoint]; [exfalso;exact(Different Equal)|exact Disjoint].
Qed.
Section Actual.
Context {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Definition source_word := low 32(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Lemma mask_equation r : List.In r NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors ->
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_id r)
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_id r))(@Econst VarOrder.T(Fuint(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_width r))(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_bits r))).
Proof. intros Member. apply NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes. apply(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selector_node_pending r);first exact Member;cbn[NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selector_nodes List.In];tauto. Qed.
Lemma compare_equation r : List.In r NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors ->
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.guard_id r)
 (@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_width r))(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_bits r))(@Eref VarOrder.T(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_id r))).
Proof. intros Member. apply NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes. apply(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selector_node_pending r);first exact Member;cbn[NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selector_nodes List.In];tauto. Qed.
Lemma compare_false_class_false r : List.In r NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors ->
 Store.acc(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.guard_id r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Member FalseCompare.
 have Facts:=(proj1(List.Forall_forall _ _) NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors_facts) r Member.
 destruct(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.partner r) as [[partner field]|] eqn:Partner.
 - have PartnerNode:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view partner
   (@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T field)(@Econst VarOrder.T(Fuint 1)[::false]))
   ltac:(apply(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.extra_node_pending r);first exact Member;unfold NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.extra_nodes;rewrite Partner;cbn[List.In];tauto).
   have ClassNode:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r)
   (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.guard_id r))(@Eref VarOrder.T partner))
   ltac:(apply(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.extra_node_pending r);first exact Member;unfold NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.extra_nodes;rewrite Partner;cbn[List.In];tauto).
   have TC:=proj1(compare_equation r Member).
   have TP:=proj1 PartnerNode.
   change (TE.vtyp(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.guard_id r)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in TC.
   change (TE.vtyp partner(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in TP.
   exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r)(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.guard_id r) partner TC TP (or_introl FalseCompare) ClassNode).
 - have Shape:=@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_shape r Facts. rewrite Partner in Shape.
   by rewrite Shape.
Qed.
Theorem wrong_width_guard_zero d r : List.In d NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors -> List.In r NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors ->
 NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.reference_width r <> NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width d ->
 andB source_word(dut_mask d)=dut_literal d ->
 is_zero(Store.acc(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 intros DM RM Different Match.
 have DF:=(proj1(List.Forall_forall _ _) NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors_facts) d DM.
 have RF:=(proj1(List.Forall_forall _ _) NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors_facts) r RM.
 have DMaskSize:size(dut_mask d)=32.
 { by rewrite /dut_mask size_zext (@NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_size d DF) (subnKC (@NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_bound32 d DF)). }
 have DLiteralSize:size(dut_literal d)=32.
 { by rewrite /dut_literal size_zext (@NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_size d DF) (subnKC (@NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_bound32 d DF)). }
 have RMaskSize:size(ref_mask r)=32 by exact(@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_padded_size r RF).
 have DLiteralLow:=low_size(dut_literal d). rewrite DLiteralSize in DLiteralLow.
 have Projected:=f_equal(low 32) Match. rewrite DLiteralLow in Projected.
 have Selected:dut_literal d == low 32(andB source_word(dut_mask d)).
 { apply/eqP. symmetry. exact Projected. }
 have Disjoint:=DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 32 source_word (dut_mask d)(ref_mask r)(dut_literal d)(ref_literal r)
 DMaskSize RMaskSize (different_width_masks d r DM RM Different) Selected.
 have ProductSize:size(andB source_word(ref_mask r))=32.
 { by rewrite size_andB /source_word size_low RMaskSize maxnn. }
 have ProductLow:=low_size(andB source_word(ref_mask r)). rewrite ProductSize in ProductLow.
 rewrite ProductLow in Disjoint.
 have Bad:low 32(ref_literal r) != andB source_word(low 32(ref_mask r)).
 { rewrite (@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_low r RF) (@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_low r RF). exact Disjoint. }
 have SourceType:TE.vtyp(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_id r)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32.
 { rewrite (@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_identifier r RF). exact(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view). }
 have Known:low 32(Store.acc(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_id r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=source_word by rewrite (@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_identifier r RF).
 have FalseCompare:=DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)
 (NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_id r)(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.guard_id r)(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_id r) 32 32 (NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_width r)(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_bits r)(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_width r)(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_bits r) source_word
 Logic.eq_refl (@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_bound r RF)(@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_size r RF)(@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_bound r RF)(@NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_size r RF) SourceType (mask_equation r RM)(compare_equation r RM) Known Bad.
 have FalseClass:=compare_false_class_false r RM FalseCompare.
 by rewrite FalseClass.
Qed.
Theorem widths_from_mask d : List.In d NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors -> andB source_word(dut_mask d)=dut_literal d ->
 (Store.acc 9119%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0 \/ Store.acc 9119%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width d)) /\
 (Store.acc 9135%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0 \/ Store.acc 9135%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width d)).
Proof.
 intros DM Match.
 have Excluded:ReferenceMemoryWidthByClass.ReferenceMemoryWidthByClass.excluded_other_widths (NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width d)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
 { intros guard width Member Different. rewrite -NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.guard_width_table in Member.
   apply List.in_map_iff in Member as [r [Equal RM]].
   have Guard:=f_equal (@fst VarOrder.T nat) Equal.
   have Width:=f_equal (@snd VarOrder.T nat) Equal.
   cbn in Guard, Width.
   have RDifferent:NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.reference_width r <> NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width d by rewrite Width.
   have Zero:=wrong_width_guard_zero d r DM RM RDifferent Match.
   by rewrite Guard in Zero. }
 have [Write Read]:=ReferenceMemoryWidthByClass.ReferenceMemoryWidthByClass.widths_range (NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width d)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width_legal d) Excluded.
 have [_ [WS WP]]:=ReferenceStoreWidthView.ReferenceStoreWidthView.field_9119 view.
 have [_ [RS RP]]:=ReferenceLoadWidthView.ReferenceLoadWidthView.field_9135 view.
 have WL:=low_size(Store.acc 9119%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite WS in WL.
 have RL:=low_size(Store.acc 9135%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite RS in RL.
 rewrite WL in WP. rewrite RL in RP.
 split; [rewrite WP;exact Write|rewrite RP;exact Read].
Qed.
Theorem write_valid_width d : List.In d NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors -> andB source_word(dut_mask d)=dut_literal d ->
 is_zero(Store.acc 8774%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 9119%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width d).
Proof.
 intros DM Match Valid. have [Write _]:=widths_from_mask d DM Match.
 have Nonzero:=ReferenceMemoryValidWidth.ReferenceMemoryValidWidth.write_valid_width_nonzero view Valid.
 destruct Write as [Zero|Width];last exact Width. rewrite Zero in Nonzero. discriminate Nonzero.
Qed.
Theorem read_valid_width d : List.In d NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors -> andB source_word(dut_mask d)=dut_literal d ->
 is_zero(Store.acc 8781%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 9135%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width d).
Proof.
 intros DM Match Valid. have [_ Read]:=widths_from_mask d DM Match.
 have Nonzero:=ReferenceMemoryValidWidth.ReferenceMemoryValidWidth.read_valid_width_nonzero view Valid.
 destruct Read as [Zero|Width];last exact Width. rewrite Zero in Nonzero. discriminate Nonzero.
Qed.
End Actual.
Print Assumptions widths_from_mask.
Print Assumptions write_valid_width.
Print Assumptions read_valid_width.
End ReferenceMemoryWidthFromMask.
