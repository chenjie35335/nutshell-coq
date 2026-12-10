From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require ReferenceMemoryWidthFromMask ReferenceMemoryInstructionView ReferenceMemoryValidWidth ReferenceMemoryInstructionActive.
Module ReferenceMemorySelectedRow.
Lemma finite_choice (A:Type) (test:A->bool) (xs:list A) :
 (exists a,List.In a xs /\ test a=false) \/ (forall a,List.In a xs ->test a=true).
Proof.
 induction xs as [|a xs IH].
 - right. intros x H. contradiction.
 - destruct(test a) eqn:T.
   + destruct IH as [[x [Member Zero]]|All].
     * left. exists x. split;[right;exact Member|exact Zero].
     * right. intros x [Equal|Member];[subst x;exact T|exact(All x Member)].
   + left. exists a. split;[left;reflexivity|exact T].
Qed.
Section Actual.
Context {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma all_classes_zero_widths : (forall r, List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors -> is_zero(Store.acc(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true) ->
 Store.acc 9119%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0 /\
 Store.acc 9135%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0.
Proof.
 intros AllZero.
 have ClassZero guard width : List.In(guard,width) ReferenceMemoryWidthByClass.ReferenceMemoryWidthByClass.guard_widths ->
 is_zero(Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { intros Member. rewrite -ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.guard_width_table in Member.
   apply List.in_map_iff in Member as [r [Equal RM]].
   have Guard:=f_equal (@fst VarOrder.T nat) Equal. cbn in Guard.
   have Zero:=AllZero r RM.
   by rewrite Guard in Zero. }
 have E8:ReferenceMemoryWidthByClass.ReferenceMemoryWidthByClass.excluded_other_widths 8 (ActualRegisterLane.ActualRegisterLane.lane_store view).
 { intros guard width Member _. exact(ClassZero guard width Member). }
 have E16:ReferenceMemoryWidthByClass.ReferenceMemoryWidthByClass.excluded_other_widths 16 (ActualRegisterLane.ActualRegisterLane.lane_store view).
 { intros guard width Member _. exact(ClassZero guard width Member). }
 have [W8 R8]:=ReferenceMemoryWidthByClass.ReferenceMemoryWidthByClass.widths_range 8 (ActualRegisterLane.ActualRegisterLane.lane_store view) (or_introl Logic.eq_refl) E8.
 have [W16 R16]:=ReferenceMemoryWidthByClass.ReferenceMemoryWidthByClass.widths_range 16 (ActualRegisterLane.ActualRegisterLane.lane_store view) (or_intror(or_introl Logic.eq_refl)) E16.
 have WZero:=ReferenceMemoryInstructionActive.ReferenceMemoryInstructionActive.two_ranges_zero _ W8 W16. have RZero:=ReferenceMemoryInstructionActive.ReferenceMemoryInstructionActive.two_ranges_zero _ R8 R16.
 have [_ [WS WP]]:=ReferenceStoreWidthView.ReferenceStoreWidthView.field_9119 view.
 have [_ [RS RP]]:=ReferenceLoadWidthView.ReferenceLoadWidthView.field_9135 view.
 have WL:=low_size(Store.acc 9119%num(ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite WS in WL.
 have RL:=low_size(Store.acc 9135%num(ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite RS in RL.
 rewrite WL in WP. rewrite RL in RP.
 split;[rewrite WP;exact WZero|rewrite RP;exact RZero].
Qed.
Theorem active_class_exists :
 (is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false \/ is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false) ->
 exists r,List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors /\ is_zero(Store.acc(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 intros Active.
 destruct(finite_choice _ (fun r=>is_zero(Store.acc(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))) ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors) as [Found|All].
 - exact Found.
 - have [W R]:=all_classes_zero_widths All.
   destruct Active as [Active|Active].
   + rewrite (ReferenceMemoryValidWidth.ReferenceMemoryValidWidth.write_valid_width_zero_equal view) W in Active. discriminate Active.
   + rewrite (ReferenceMemoryValidWidth.ReferenceMemoryValidWidth.read_valid_width_zero_equal view) R in Active. discriminate Active.
Qed.
Theorem active_class_matches r : List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors ->
 is_zero(Store.acc(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 andB (ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.source_word view)
 (ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)=
 ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r.
Proof.
 intros RM Active.
 have RF:=(proj1(List.Forall_forall _ _) ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors_facts) r RM.
 case Match:(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r ==
 andB (ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.source_word view)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)).
 - move/eqP:Match=>Match. symmetry. exact Match.
 - exfalso.
   have Bad:low 32(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r) !=
   andB (ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.source_word view)(low 32(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)).
   { rewrite (@ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_low r RF) (@ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_low r RF). by rewrite Match. }
   have SourceType:TE.vtyp(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_id r)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32.
   { rewrite (@ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_identifier r RF). exact(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view). }
   have Known:low 32(Store.acc(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.source_word view.
   { by rewrite (@ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_identifier r RF). }
   have FalseCompare:=DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)
   (ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_id r)(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.guard_id r)(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.source_id r) 32 32 (ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_width r)(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_bits r)(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_width r)(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_bits r)
   (ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.source_word view)
   Logic.eq_refl (@ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_bound r RF)(@ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.mask_size r RF)(@ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_bound r RF)(@ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.literal_size r RF) SourceType
   (ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.mask_equation view r RM)
   (ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.compare_equation view r RM) Known Bad.
   have FalseClass:=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.compare_false_class_false view r RM FalseCompare.
   rewrite FalseClass in Active. discriminate Active.
Qed.
End Actual.
Print Assumptions active_class_exists.
Print Assumptions active_class_matches.
End ReferenceMemorySelectedRow.
