From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require DUTIMNormalFU3Tables DUTIMNormalFU3Matches DUTIMCSRMaskExclusion FrontendIMInstructionDomain DUTRawRegisterIndex DecoderMaskDisjoint DecoderMaskProjection ParameterizedRFTransitionCone.
Module DUTIMNormalFU3Actual.












Local Opaque NutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp Store.acc.
Local Opaque NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries0 NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries1 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Lemma non_system_original r:List.In r NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.non_system_rows ->List.In r NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows.
Proof. exact(@NutProof.DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.filtered_member NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_row (fun r=>(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r!=30276%num)&&(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r!=30289%num))NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows r). Qed.
Lemma fu3_entry_original e:List.In e NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.fu3_entries ->List.In e(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false).
Proof. exact(@NutProof.DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.filtered_member NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entry(fun e=>NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e\in NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.fu3_guards)(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false)e). Qed.
Lemma disjoint_match r e word:
 List.In r NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.non_system_rows ->List.In e NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.fu3_entries ->
 NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r=andB(low 32 word)(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r) ->NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches e word=false.
Proof.
 move=>Member Entry Pattern.
 have Row:=proj1(List.Forall_forall _ _)NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.members r(non_system_original r Member).
 have[Width _]:=proj1(List.Forall_forall _ _)NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.padded r Row.
 have Table:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.fu3_disjoint Member.
 have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Table Entry.
 case Selected:(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches e word);last reflexivity.
 move/eqP:Selected=>Selected.
 change(NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.literal64 e=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(andB word(NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.mask64 e)))in Selected.
 have Other:=f_equal(low 32)Selected.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:32<=64))DecoderMaskProjection.DecoderMaskProjection.low_andB in Other.
 have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32 word)(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r)(low 32(NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.mask64 e))(size_low _ _)Width(size_low _ _).
 rewrite -Pattern -Other in Cross. by rewrite Cross eqxx in Different.
Qed.
Lemma matches_fit64 e word:NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches e(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word)=NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches e word.
Proof.
 unfold NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !DecoderMaskProjection.DecoderMaskProjection.low_andB.
 by rewrite(low_low _ (Logic.eq_refl true:64<=64)).
Qed.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem normal_fu3_system:
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 DUTFUPriorityLane0.DUTFUPriorityLane0.value_50655(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3 ->
 exists r,List.In r NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows /\
 ((NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r==30276%num)||(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r==30289%num))=true /\
 NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r=andB(low 32(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r).
Proof.
 move=>[r[IM Pattern0]]FU. have Pattern:=esym Pattern0.
 case System:((NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r==30276%num)||(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r==30289%num)).
 - exists r. exact(conj IM(conj System Pattern)).
 - exfalso.
   have NonSystem:List.In r NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.non_system_rows.
   { unfold NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.non_system_rows. apply List.filter_In. split;first exact IM.
     move/norP:System=>[Not0 Not1]. apply/andP. exact(conj Not0 Not1). }
   have Raw:=DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view.
   have Shape:size(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))= 64 by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
   have RawPattern:NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r=andB(low 32(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r).
   { by rewrite -Raw. }
   have Coverage:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.coverage NonSystem.
   have[e[Entry Match]]:=@NutProof.DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.has_list_exists NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entry(fun e=>NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.same_mask r e&&(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e\in NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.non3_guards))(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false)Coverage.
   move/andP:Match=>[Same Non3].
   have Positive:=DUTIMNormalFU3Matches.DUTIMNormalFU3Matches.same_matches r e _ IM Entry Shape Same RawPattern.
   have Value:=NutProof.DUTClassMaskConditions.DUTClassMaskConditions.actual_condition view false e Entry.
   change(Store.acc(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches e(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))])in Value.
   rewrite -matches_fit64 Positive in Value.
   have Disabled:forall guard,List.In guard NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.fu3_guards ->is_zero(Store.acc guard(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { move=>guard Member.
     have Cover:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.fu3_entry_coverage Member.
     have[x[X SameX]]:=@NutProof.DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.has_list_exists NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entry(fun x=>NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node x==guard)NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.fu3_entries Cover.
     move/eqP:SameX=>SameX.
     have Zero:=disjoint_match r x _ NonSystem X RawPattern.
     have Actual:=NutProof.DUTClassMaskConditions.DUTClassMaskConditions.actual_condition view false x(fu3_entry_original x X).
     change(Store.acc(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node x)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches x(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))])in Actual.
     rewrite -matches_fit64 Zero SameX in Actual. by rewrite Actual. }
   have No3:forall row,List.In row NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table ->NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind row=NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU3 ->is_zero(Store.acc(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard row)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { move=>row Member Kind. apply Disabled. unfold NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.fu3_guards.
     apply List.in_map_iff. exists row. split;first reflexivity.
     apply List.filter_In. split;first exact Member. by rewrite Kind. }
   have Live:exists row,List.In row NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table /\NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind row<>NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU3 /\is_zero(Store.acc(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard row)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
   { have Member:=LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ Non3.
     unfold NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.non3_guards in Member. apply List.in_map_iff in Member.
     destruct Member as[row[SameGuard InFiltered]]. apply List.filter_In in InFiltered.
     destruct InFiltered as[InTable Kind]. exists row. split;first exact InTable. split.
       - destruct(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind row);try discriminate;contradiction.
       - by rewrite SameGuard Value. }
   apply(NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.no_default_fu3 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)No3 Live).
   by rewrite -NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_table_fold.
Qed.
End Actual.
End DUTIMNormalFU3Actual.
Print Assumptions DUTIMNormalFU3Actual.normal_fu3_system.
