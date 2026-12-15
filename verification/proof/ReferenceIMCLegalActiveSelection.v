From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CRegisterAddReferenceExclusion ReferenceSLLWGuardExclusion FrontendIMCLegalInstructionDomain ReferenceIMCLegalDefaultDecode ReferenceBitwiseGuardExclusion ReferenceMemoryInstructionView ReferenceADDINoExceptionUnblocked IMCNoExceptionExecutionDomain DecoderMaskProjection ActualFlatEdgeView ActualRegisterLane.
Module ReferenceIMCLegalActiveSelection.
Definition normal_rows:=filter(fun r=>low 2(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r)!=ones 2)ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Lemma normal_row_count:size normal_rows=32.
Proof. vm_compute;reflexivity. Qed.
Lemma handler_coverage:all(fun id=>id \in (map ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows++[::26816%num]))ReferenceIMCLegalDefaultDecode.ReferenceIMCLegalDefaultDecode.guards=true.
Proof. vm_compute;reflexivity. Qed.
Lemma default_only_addi:all(fun r=>(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r==34651%num)||(andB(from_nat 32 19)(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r)!=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r))ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma mask_low_two:all(fun r=>low 2(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r)==ones 2)ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem clear_selects_row:
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 14810%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 exists r,List.In r ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows /\is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Valid Clear.
 have[id[Member Selected]]:=ReferenceIMCLegalDefaultDecode.ReferenceIMCLegalDefaultDecode.clear_selects_handler view Valid Clear.
 have Covered:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ handler_coverage Member.
 rewrite mem_cat mem_seq1 in Covered. move/orP:Covered=>[Mapped|/eqP Disabled].
 - have InMap:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Mapped.
   apply List.in_map_iff in InMap as[r[Same Row]]. exists r. split;first exact Row. by rewrite Same.
 - subst id. rewrite(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.disabled_false view)in Selected. discriminate Selected.
Qed.
Theorem clear_is_unblocked:
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 14810%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 41233%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Valid Clear.
 have Shape:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view.
 rewrite Valid in Shape.
 case Original:(is_zero(Store.acc 41233%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have[r[Member Selected]]:=clear_selects_row Valid Clear.
 have Pattern:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern r view Member(CRegisterAddReferenceExclusion.CRegisterAddReferenceExclusion.compare_active view r Member Selected).
 rewrite Original in Shape. rewrite Shape in Pattern.
 change(andB(from_nat 32 19)(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r)=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r)in Pattern.
 have Only:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ default_only_addi Member.
 move/orP:Only=>[/eqP Same|Different].
 - have Addi:is_zero(Store.acc 34651%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite -Same.
   have Raised:=ReferenceADDINoExceptionUnblocked.ReferenceADDINoExceptionUnblocked.blocked_raises view Addi Original.
   rewrite Raised in Clear. discriminate Clear.
 - move/negP:Different=>Different. exfalso. apply Different. apply/eqP. exact Pattern.
Qed.
Theorem actual_normal_selection:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 14810%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 exists r,List.In r normal_rows /\is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Legal Valid Clear.
 have Original:=clear_is_unblocked Valid Clear.
 have Shape:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view.
 rewrite Valid Original in Shape.
 have Compressed:low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))!=ones 2.
 { rewrite Shape(low_low _ (Logic.eq_refl true:2<=32)). exact(FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_word_low_two _ Legal). }
 have[r[Member Selected]]:=clear_selects_row Valid Clear.
 have Pattern:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern r view Member(CRegisterAddReferenceExclusion.CRegisterAddReferenceExclusion.compare_active view r Member Selected).
 have /eqP Mask:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ mask_low_two Member.
 have Different:low 2(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r)!=ones 2.
 { case Eq:(low 2(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r)==ones 2);last reflexivity.
   move/eqP:Eq=>Literal.
   have Low:=f_equal(low 2)Pattern.
   rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB Mask(low_low _ (Logic.eq_refl true:2<=32))Literal in Low.
   have One:=andB1(low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))). rewrite size_low in One.
   rewrite One in Low. by rewrite Low eqxx in Compressed. }
 exists r. split;last exact Selected.
 apply List.filter_In. exact(conj Member Different).
Qed.
Theorem actual_valid_clear_selection:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.reference_clear(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 exists r,List.In r normal_rows /\is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof. move=>Legal Valid Clear Reset. exact(actual_normal_selection Legal Valid(Clear Reset Valid)). Qed.
End Actual.
End ReferenceIMCLegalActiveSelection.
