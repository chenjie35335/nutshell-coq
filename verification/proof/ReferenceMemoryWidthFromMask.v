From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require ReferenceMemoryInstructionRowsBindings ReferenceMemoryInstructionView DecoderMaskMismatchProjection DecoderMaskDisjoint BooleanNodeZero ReferenceMemoryValidWidth.
Module ReferenceMemoryWidthFromMask.
Module B:=ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.
Module D:=DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module N:=LoFormalNodeEquations.LoFormalNodeEquations.
Definition dut_mask d := zext(32-D.mask_width d)(D.mask_bits d).
Definition dut_literal d := zext(32-D.literal_width d)(D.literal_bits d).
Definition ref_mask r := zext(32-B.mask_width r)(B.mask_bits r).
Definition ref_literal r := zext(32-B.literal_width r)(B.literal_bits r).
Lemma different_width_masks d r : List.In d D.selectors -> List.In r B.selectors ->
 B.reference_width r <> B.selected_width d ->
 andB(dut_literal d)(ref_mask r) != andB(ref_literal r)(dut_mask d).
Proof.
 intros DM RM Different.
 have Row:=N.all_list_member _ _ _ _ B.compatibility DM.
 have Check:=N.all_list_member _ _ _ _ Row RM.
 unfold B.compatible in Check.
 move/orP:Check=>[/eqP Equal|Disjoint]; [exfalso;exact(Different Equal)|exact Disjoint].
Qed.
Section Actual.
Context {choices phase previous inputs states} (view:V.edge_view choices phase previous inputs states).
Definition source_word := low 32(Store.acc 14936%num(L.lane_store view)).
Lemma mask_equation r : List.In r B.selectors ->
 N.final_node_equation choices phase [::](V.view_types view)(L.lane_store view)(B.mask_id r)
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T(B.source_id r))(@Econst VarOrder.T(Fuint(B.mask_width r))(B.mask_bits r))).
Proof. intros Member. apply V.view_nodes. apply(B.selector_node_pending r);first exact Member;cbn[B.selector_nodes List.In];tauto. Qed.
Lemma compare_equation r : List.In r B.selectors ->
 N.final_node_equation choices phase [::](V.view_types view)(L.lane_store view)(B.guard_id r)
 (@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint(B.literal_width r))(B.literal_bits r))(@Eref VarOrder.T(B.mask_id r))).
Proof. intros Member. apply V.view_nodes. apply(B.selector_node_pending r);first exact Member;cbn[B.selector_nodes List.In];tauto. Qed.
Lemma compare_false_class_false r : List.In r B.selectors ->
 Store.acc(B.guard_id r)(L.lane_store view)=[::false] ->
 Store.acc(B.class_guard r)(L.lane_store view)=[::false].
Proof.
 intros Member FalseCompare.
 have Facts:=(proj1(List.Forall_forall _ _) B.selectors_facts) r Member.
 destruct(B.partner r) as [[partner field]|] eqn:Partner.
 - have PartnerNode:=V.view_nodes view partner
   (@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T field)(@Econst VarOrder.T(Fuint 1)[::false]))
   ltac:(apply(B.extra_node_pending r);first exact Member;unfold B.extra_nodes;rewrite Partner;cbn[List.In];tauto).
   have ClassNode:=V.view_nodes view (B.class_guard r)
   (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T(B.guard_id r))(@Eref VarOrder.T partner))
   ltac:(apply(B.extra_node_pending r);first exact Member;unfold B.extra_nodes;rewrite Partner;cbn[List.In];tauto).
   have TC:=proj1(compare_equation r Member).
   have TP:=proj1 PartnerNode.
   change (TE.vtyp(B.guard_id r)(V.view_types view)=Fuint 1) in TC.
   change (TE.vtyp partner(V.view_types view)=Fuint 1) in TP.
   exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](V.view_types view)(L.lane_store view)(B.class_guard r)(B.guard_id r) partner TC TP (or_introl FalseCompare) ClassNode).
 - have Shape:=@B.class_shape r Facts. rewrite Partner in Shape.
   by rewrite Shape.
Qed.
Theorem wrong_width_guard_zero d r : List.In d D.selectors -> List.In r B.selectors ->
 B.reference_width r <> B.selected_width d ->
 andB source_word(dut_mask d)=dut_literal d ->
 is_zero(Store.acc(B.class_guard r)(L.lane_store view))=true.
Proof.
 intros DM RM Different Match.
 have DF:=(proj1(List.Forall_forall _ _) D.selectors_facts) d DM.
 have RF:=(proj1(List.Forall_forall _ _) B.selectors_facts) r RM.
 have DMaskSize:size(dut_mask d)=32.
 { by rewrite /dut_mask size_zext (@D.mask_size d DF) (subnKC (@D.mask_bound32 d DF)). }
 have DLiteralSize:size(dut_literal d)=32.
 { by rewrite /dut_literal size_zext (@D.literal_size d DF) (subnKC (@D.literal_bound32 d DF)). }
 have RMaskSize:size(ref_mask r)=32 by exact(@B.mask_padded_size r RF).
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
 { rewrite (@B.literal_low r RF) (@B.mask_low r RF). exact Disjoint. }
 have SourceType:TE.vtyp(B.source_id r)(V.view_types view)=Fuint 32.
 { rewrite (@B.source_identifier r RF). exact(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view). }
 have Known:low 32(Store.acc(B.source_id r)(L.lane_store view))=source_word by rewrite (@B.source_identifier r RF).
 have FalseCompare:=DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::](V.view_types view)(L.lane_store view)
 (B.mask_id r)(B.guard_id r)(B.source_id r) 32 32 (B.mask_width r)(B.mask_bits r)(B.literal_width r)(B.literal_bits r) source_word
 Logic.eq_refl (@B.mask_bound r RF)(@B.mask_size r RF)(@B.literal_bound r RF)(@B.literal_size r RF) SourceType (mask_equation r RM)(compare_equation r RM) Known Bad.
 have FalseClass:=compare_false_class_false r RM FalseCompare.
 by rewrite FalseClass.
Qed.
Theorem widths_from_mask d : List.In d D.selectors -> andB source_word(dut_mask d)=dut_literal d ->
 (Store.acc 9119%num(L.lane_store view)=from_nat 7 0 \/ Store.acc 9119%num(L.lane_store view)=from_nat 7(B.selected_width d)) /\
 (Store.acc 9135%num(L.lane_store view)=from_nat 7 0 \/ Store.acc 9135%num(L.lane_store view)=from_nat 7(B.selected_width d)).
Proof.
 intros DM Match.
 have Excluded:ReferenceMemoryWidthByClass.ReferenceMemoryWidthByClass.excluded_other_widths (B.selected_width d)(L.lane_store view).
 { intros guard width Member Different. rewrite -B.guard_width_table in Member.
   apply List.in_map_iff in Member as [r [Equal RM]].
   have Guard:=f_equal (@fst VarOrder.T nat) Equal.
   have Width:=f_equal (@snd VarOrder.T nat) Equal.
   cbn in Guard, Width.
   have RDifferent:B.reference_width r <> B.selected_width d by rewrite Width.
   have Zero:=wrong_width_guard_zero d r DM RM RDifferent Match.
   by rewrite Guard in Zero. }
 have [Write Read]:=ReferenceMemoryWidthByClass.ReferenceMemoryWidthByClass.widths_range (B.selected_width d)(L.lane_store view)(B.selected_width_legal d) Excluded.
 have [_ [WS WP]]:=ReferenceStoreWidthView.ReferenceStoreWidthView.field_9119 view.
 have [_ [RS RP]]:=ReferenceLoadWidthView.ReferenceLoadWidthView.field_9135 view.
 have WL:=low_size(Store.acc 9119%num(L.lane_store view)). rewrite WS in WL.
 have RL:=low_size(Store.acc 9135%num(L.lane_store view)). rewrite RS in RL.
 rewrite WL in WP. rewrite RL in RP.
 split; [rewrite WP;exact Write|rewrite RP;exact Read].
Qed.
Theorem write_valid_width d : List.In d D.selectors -> andB source_word(dut_mask d)=dut_literal d ->
 is_zero(Store.acc 8774%num(L.lane_store view))=false ->
 Store.acc 9119%num(L.lane_store view)=from_nat 7(B.selected_width d).
Proof.
 intros DM Match Valid. have [Write _]:=widths_from_mask d DM Match.
 have Nonzero:=ReferenceMemoryValidWidth.ReferenceMemoryValidWidth.write_valid_width_nonzero view Valid.
 destruct Write as [Zero|Width];last exact Width. rewrite Zero in Nonzero. discriminate Nonzero.
Qed.
Theorem read_valid_width d : List.In d D.selectors -> andB source_word(dut_mask d)=dut_literal d ->
 is_zero(Store.acc 8781%num(L.lane_store view))=false ->
 Store.acc 9135%num(L.lane_store view)=from_nat 7(B.selected_width d).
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
