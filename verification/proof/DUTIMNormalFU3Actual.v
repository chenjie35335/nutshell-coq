From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require DUTIMNormalFU3Tables DUTIMNormalFU3Matches DUTIMCSRMaskExclusion FrontendIMInstructionDomain DUTRawRegisterIndex DecoderMaskDisjoint DecoderMaskProjection ParameterizedRFTransitionCone.
Module DUTIMNormalFU3Actual.
Module Q:=DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.
Module E:=DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.
Module B:=Q.B.
Module T:=Q.T.
Module R:=Q.R.
Module G:=Q.G.
Module RB:=Q.RB.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Local Opaque NutCoreModel.lo_module_0_stmts C.pending C.type_env TE.vtyp Store.acc.
Local Opaque B.entries0 B.entries1 T.table G.im_rows RB.all_rows.
Lemma non_system_original r:List.In r Q.non_system_rows ->List.In r G.im_rows.
Proof. exact(@E.filtered_member RB.mask_row (fun r=>(RB.class_id r!=30276%num)&&(RB.class_id r!=30289%num))G.im_rows r). Qed.
Lemma fu3_entry_original e:List.In e Q.fu3_entries ->List.In e(B.entries false).
Proof. exact(@E.filtered_member B.entry(fun e=>B.condition_node e\in Q.fu3_guards)(B.entries false)e). Qed.
Lemma disjoint_match r e word:
 List.In r Q.non_system_rows ->List.In e Q.fu3_entries ->
 R.literal32 r=andB(low 32 word)(R.mask32 r) ->B.matches e word=false.
Proof.
 move=>Member Entry Pattern.
 have Row:=proj1(List.Forall_forall _ _)G.members r(non_system_original r Member).
 have[Width _]:=proj1(List.Forall_forall _ _)R.padded r Row.
 have Table:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Q.fu3_disjoint Member.
 have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Table Entry.
 case Selected:(B.matches e word);last reflexivity.
 move/eqP:Selected=>Selected.
 change(Q.literal64 e=C.fit(Fuint 64)(andB word(Q.mask64 e)))in Selected.
 have Other:=f_equal(low 32)Selected.
 rewrite P.fit_uint_low(low_low _ (Logic.eq_refl true:32<=64))DecoderMaskProjection.DecoderMaskProjection.low_andB in Other.
 have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32 word)(R.mask32 r)(low 32(Q.mask64 e))(size_low _ _)Width(size_low _ _).
 rewrite -Pattern -Other in Cross. by rewrite Cross eqxx in Different.
Qed.
Lemma matches_fit64 e word:B.matches e(C.fit(Fuint 64)word)=B.matches e word.
Proof.
 unfold B.matches. rewrite !P.fit_uint_low !DecoderMaskProjection.DecoderMaskProjection.low_andB.
 by rewrite(low_low _ (Logic.eq_refl true:64<=64)).
Qed.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem normal_fu3_system:
 D.im_word(Store.acc 3388%num(A.lane_store view)) ->
 DUTFUPriorityLane0.DUTFUPriorityLane0.value_50655(A.lane_store view)=from_nat 3 3 ->
 exists r,List.In r G.im_rows /\
 ((RB.class_id r==30276%num)||(RB.class_id r==30289%num))=true /\
 R.literal32 r=andB(low 32(Store.acc 3388%num(A.lane_store view)))(R.mask32 r).
Proof.
 move=>[r[IM Pattern0]]FU. have Pattern:=esym Pattern0.
 case System:((RB.class_id r==30276%num)||(RB.class_id r==30289%num)).
 - exists r. exact(conj IM(conj System Pattern)).
 - exfalso.
   have NonSystem:List.In r Q.non_system_rows.
   { unfold Q.non_system_rows. apply List.filter_In. split;first exact IM.
     move/norP:System=>[Not0 Not1]. apply/andP. exact(conj Not0 Not1). }
   have Raw:=DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view.
   have Shape:size(C.fit(Fuint 64)(Store.acc 48390%num(A.lane_store view)))= 64 by rewrite P.fit_uint_low size_low.
   have RawPattern:R.literal32 r=andB(low 32(C.fit(Fuint 64)(Store.acc 48390%num(A.lane_store view))))(R.mask32 r).
   { by rewrite -Raw. }
   have Coverage:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Q.coverage NonSystem.
   have[e[Entry Match]]:=@E.has_list_exists B.entry(fun e=>Q.same_mask r e&&(B.condition_node e\in Q.non3_guards))(B.entries false)Coverage.
   move/andP:Match=>[Same Non3].
   have Positive:=DUTIMNormalFU3Matches.DUTIMNormalFU3Matches.same_matches r e _ IM Entry Shape Same RawPattern.
   have Value:=B.actual_condition view false e Entry.
   change(Store.acc(B.condition_node e)(A.lane_store view)=[::B.matches e(Store.acc 48390%num(A.lane_store view))])in Value.
   rewrite -matches_fit64 Positive in Value.
   have Disabled:forall guard,List.In guard Q.fu3_guards ->is_zero(Store.acc guard(A.lane_store view))=true.
   { move=>guard Member.
     have Cover:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Q.fu3_entry_coverage Member.
     have[x[X SameX]]:=@E.has_list_exists B.entry(fun x=>B.condition_node x==guard)Q.fu3_entries Cover.
     move/eqP:SameX=>SameX.
     have Zero:=disjoint_match r x _ NonSystem X RawPattern.
     have Actual:=B.actual_condition view false x(fu3_entry_original x X).
     change(Store.acc(B.condition_node x)(A.lane_store view)=[::B.matches x(Store.acc 48390%num(A.lane_store view))])in Actual.
     rewrite -matches_fit64 Zero SameX in Actual. by rewrite Actual. }
   have No3:forall row,List.In row T.table ->T.kind row=T.FU3 ->is_zero(Store.acc(T.guard row)(A.lane_store view))=true.
   { move=>row Member Kind. apply Disabled. unfold Q.fu3_guards.
     apply List.in_map_iff. exists row. split;first reflexivity.
     apply List.filter_In. split;first exact Member. by rewrite Kind. }
   have Live:exists row,List.In row T.table /\T.kind row<>T.FU3 /\is_zero(Store.acc(T.guard row)(A.lane_store view))=false.
   { have Member:=LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ Non3.
     unfold Q.non3_guards in Member. apply List.in_map_iff in Member.
     destruct Member as[row[SameGuard InFiltered]]. apply List.filter_In in InFiltered.
     destruct InFiltered as[InTable Kind]. exists row. split;first exact InTable. split.
       - destruct(T.kind row);try discriminate;contradiction.
       - by rewrite SameGuard Value. }
   apply(Q.no_default_fu3 T.table(A.lane_store view)No3 Live).
   by rewrite -T.fu_table_fold.
Qed.
End Actual.
End DUTIMNormalFU3Actual.
Print Assumptions DUTIMNormalFU3Actual.normal_fu3_system.
