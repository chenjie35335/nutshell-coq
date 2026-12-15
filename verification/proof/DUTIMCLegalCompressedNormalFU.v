From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require FrontendIMCLegalInstructionDomain ReferenceRFStandardSourceLeaves FrontendIMCInstructionDomain RVCInstructionPatterns DUTIMNormalFU3Tables DUTIMNormalFU3Actual DUTIMCSRMaskExclusion DecoderMaskProjection DecoderMaskLift32 DecoderMaskExtract DecoderMaskDisjoint DUTRawRegisterIndex.
Module DUTIMCLegalCompressedNormalFU.
Definition ordinary_c_word word:Prop:=exists row,
 List.In row FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.c_rows /\
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard row(low 32 word)=true /\
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.legal row(low 32 word)=true.
Lemma legal_fields_low16 row word:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.legal row(low 32(low 16 word))=
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.legal row(low 32 word).
Proof.
 do 33(case:row=>[|row];first(
 unfold FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.legal,
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.rd_nonzero,
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.nzimm;
 rewrite ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ Logic.eq_refl)
 ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 5 32 _ Logic.eq_refl)
 ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 32 _ Logic.eq_refl)
 ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 12 32 _ Logic.eq_refl)
 ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 16 _ Logic.eq_refl)
 ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 5 16 _ Logic.eq_refl)
 ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 16 _ Logic.eq_refl)
 ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 12 16 _ Logic.eq_refl);reflexivity)).
 reflexivity.
Qed.
Lemma rows_partition:all(fun row=>(row==28)||(row \in FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.c_rows))FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_rows=true.
Proof. vm_compute;reflexivity. Qed.
Theorem from_legal_not_break word:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_word word ->
 low 16 word<>from_nat 16 36866 ->ordinary_c_word word.
Proof.
 move=>[row[Member[Guard Legal]]]NotBreak.
 have Part:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ rows_partition Member.
 move/orP:Part=>[/eqP Same|Inside].
 - subst row. move/andP:Guard=>[/eqP Match _].
   have Field:=DecoderMaskProjection.DecoderMaskProjection.fitted_masked_match_low 16 64(low 32(low 16 word)) (RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern 28))(RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern 28)) Logic.eq_refl Logic.eq_refl(Logic.eq_sym Match).
   rewrite(low_low _ (Logic.eq_refl true:16<=32))(low_low _ (leqnn 16))in Field.
   exfalso. apply NotBreak. exact Field.
 - exists row. split;first exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Inside).
   split;[by rewrite(FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.class_guard_low16 row word Member)|by rewrite -legal_fields_low16].
Qed.
Theorem break_from_low16 word:
 low 16 word=from_nat 16 36866 ->RVCInstructionPatterns.RVCInstructionPatterns.class_guard 28 word=true.
Proof.
 move=>Equal. unfold RVCInstructionPatterns.RVCInstructionPatterns.class_guard,RVCInstructionPatterns.RVCInstructionPatterns.matches,RVCInstructionPatterns.RVCInstructionPatterns.exclusion.
 have Mask:RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern 28)=zext 48(ones 16)by reflexivity.
 rewrite Mask DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have Keep:low 64(zext 48(ones 16))=zext 48(ones 16)by reflexivity.
 rewrite Keep(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 16 48 word(ones 16)(size_ones 16)).
 have One:=andB1(low 16 word). rewrite size_low in One. rewrite One Equal. vm_compute;reflexivity.
Qed.
Theorem c_word_cases word:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_word word ->
 ordinary_c_word word \/RVCInstructionPatterns.RVCInstructionPatterns.class_guard 28 word=true.
Proof.
 move=>Legal. case Equal:(low 16 word==from_nat 16 36866).
 - right. exact(break_from_low16 word(eqP Equal)).
 - left. apply(from_legal_not_break word Legal). move=>Same. rewrite Same eqxx in Equal. discriminate Equal.
Qed.
Definition selected row:=nth(DUTClassMaskConditions.DUTClassMaskConditions.Entry 0%num 0%num 0[::]0[::])(DUTClassMaskConditions.DUTClassMaskConditions.entries false)(64+row).
Definition same_low row e:=
 (low 32(DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.mask64 e)==low 32(RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row))) &&
 (low 32(DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.literal64 e)==low 32(RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row))).
Lemma selected_cert:all(fun row=>(64+row<size(DUTClassMaskConditions.DUTClassMaskConditions.entries false)) &&
 same_low row(selected row) &&(DUTClassMaskConditions.DUTClassMaskConditions.condition_node(selected row)\in DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.non3_guards))FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.c_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma seq_nth_in (A0:Type)(default:A0) rows n:
 n<size rows ->List.In(nth default rows n)rows.
Proof.
 elim:rows n=>[|head tail IH]n.
 - cbn[size]. move=>Impossible. destruct n;discriminate Impossible.
 - destruct n as[|n].
   + move=>_. left;reflexivity.
   + cbn[nth size]. move=>Bound. right. apply IH. exact Bound.
Qed.
Lemma selected_member row:List.In row FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.c_rows ->List.In(selected row)(DUTClassMaskConditions.DUTClassMaskConditions.entries false).
Proof.
 move=>Member. have Cert:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_cert Member.
 move/andP:Cert=>[/andP[Bound _] _]. unfold selected.
 exact(@seq_nth_in DUTClassMaskConditions.DUTClassMaskConditions.entry (DUTClassMaskConditions.DUTClassMaskConditions.Entry 0%num 0%num 0[::]0[::]) (DUTClassMaskConditions.DUTClassMaskConditions.entries false)(64+row)Bound).
Qed.
Lemma match_low row word:
 RVCInstructionPatterns.RVCInstructionPatterns.matches row(low 32 word)=true ->
 low 32(RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row))=andB(low 32 word)(low 32(RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row))).
Proof.
 move/eqP=>Match. have Low:=f_equal(low 32)Match.
 by rewrite(low_low _ (Logic.eq_refl true:32<=64))DecoderMaskProjection.DecoderMaskProjection.low_andB(low_low _ (leqnn 32))in Low.
Qed.
Lemma same_matches row e word:
 List.In e(DUTClassMaskConditions.DUTClassMaskConditions.entries false) ->size word=64 ->same_low row e=true ->
 RVCInstructionPatterns.RVCInstructionPatterns.matches row(low 32 word)=true ->DUTClassMaskConditions.DUTClassMaskConditions.matches e word=true.
Proof.
 move=>Entry Width /andP[/eqP Mask /eqP Literal]Match.
 have Pattern:=match_low row word Match.
 have Pad:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.padding Entry.
 move/andP:Pad=>[/eqP PadMask /eqP PadLiteral].
 change((DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.literal64 e==LoCircuit.LoCircuit.fit(Fuint 64)(andB word(DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.mask64 e)))=true).
 rewrite PadMask PadLiteral(DecoderMaskLift32.DecoderMaskLift32.masked64 word _ Width(size_low _ _)) Mask Literal -Pattern.
 have Len:size(low 32(RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row))++zeros 32)=64 by rewrite size_cat size_low size_zeros.
 by rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ Len)eqxx.
Qed.
Definition exceptional row e:=
 ((row==0)&&(DUTClassMaskConditions.DUTClassMaskConditions.condition_node e==50789%num)) ||
 (((row==29)||(row==30))&&(DUTClassMaskConditions.DUTClassMaskConditions.condition_node e==50847%num)).
Lemma disjoint_cert:all(fun row=>all(fun e=>
 (andB(low 32(RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row)))(low 32(DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.mask64 e)) !=
  andB(low 32(DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.literal64 e))(low 32(RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row)))) ||exceptional row e)DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.fu3_entries)FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.c_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma illegal_fields:all(fun e=>
 (DUTClassMaskConditions.DUTClassMaskConditions.condition_node e!=50789%num) ||
 ((extract 12 5(DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.mask64 e)==ones 8)&&(extract 12 5(DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.literal64 e)==zeros 8)))DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.fu3_entries=true.
Proof. vm_compute;reflexivity. Qed.
Lemma break_fields:all(fun e=>
 (DUTClassMaskConditions.DUTClassMaskConditions.condition_node e!=50847%num) ||
 ((extract 11 7(DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.mask64 e)==ones 5)&&(extract 11 7(DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.literal64 e)==zeros 5)&&
  (extract 6 2(DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.mask64 e)==ones 5)&&(extract 6 2(DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.literal64 e)==zeros 5)))DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.fu3_entries=true.
Proof. vm_compute;reflexivity. Qed.
Lemma extracted_low hi lo word:hi<32 ->extract hi lo(low 32 word)=extract hi lo word.
Proof. move=>Bound. have B:hi+1<=32 by rewrite addn1;exact Bound. unfold extract. rewrite(low_low _ B). reflexivity. Qed.
Lemma compressed_match_false word e:
 ordinary_c_word word ->List.In e DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.fu3_entries ->DUTClassMaskConditions.DUTClassMaskConditions.matches e word=false.
Proof.
 move=>[row[Member[Guard Legal]]]Entry.
 have G:=Guard. move/andP:G=>[Match Exclusion].
 have Pattern:=match_low row word Match.
 have Cert:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ disjoint_cert Member.
 have CertE:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Cert Entry.
 case Selected:(DUTClassMaskConditions.DUTClassMaskConditions.matches e word);last reflexivity.
 move/eqP:Selected=>Selected. change(DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.literal64 e=LoCircuit.LoCircuit.fit(Fuint 64)(andB word(DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.mask64 e)))in Selected.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in Selected.
 have Other:=f_equal(low 32)Selected.
 rewrite(low_low _ (Logic.eq_refl true:32<=64))DecoderMaskProjection.DecoderMaskProjection.low_andB in Other.
 move/orP:CertE=>[Different|Exceptional].
 - have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32 word)(low 32(RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row)))(low 32(DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.mask64 e))(size_low _ _)(size_low _ _)(size_low _ _).
   rewrite -Pattern -Other in Cross. by rewrite Cross eqxx in Different.
 - move/orP:Exceptional=>[/andP[/eqP Row /eqP Node]|/andP[Rows /eqP Node]].
   + subst row. have F:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ illegal_fields Entry.
     rewrite Node eqxx /= in F. move/andP:F=>[/eqP Mask /eqP Literal].
     have Field:=DecoderMaskExtract.DecoderMaskExtract.fitted_masked_match_field 12 5 64 word _ _ (Logic.eq_refl true)Mask Selected.
     rewrite Literal in Field. change((extract 12 5(low 32 word)!=zeros 8)=true)in Legal.
     rewrite(extracted_low 12 5 word (Logic.eq_refl true))Field eqxx in Legal. discriminate Legal.
   + have F:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ break_fields Entry.
     rewrite Node eqxx /= in F. move/andP:F=>[/andP[/andP[/eqP MaskRD /eqP LitRD]/eqP MaskRS]/eqP LitRS].
     move/orP:Rows=>[/eqP Row|/eqP Row];subst row.
     * have Field:=DecoderMaskExtract.DecoderMaskExtract.fitted_masked_match_field 11 7 64 word _ _ (Logic.eq_refl true)MaskRD Selected.
       rewrite LitRD in Field. move/andP:Guard=>[_ Exclude].
       change((extract 11 7(low 32 word)!=zeros 5)=true)in Exclude.
       rewrite(extracted_low 11 7 word (Logic.eq_refl true))Field eqxx in Exclude. discriminate Exclude.
     * have Field:=DecoderMaskExtract.DecoderMaskExtract.fitted_masked_match_field 6 2 64 word _ _ (Logic.eq_refl true)MaskRS Selected.
       rewrite LitRS in Field. move/andP:Guard=>[_ Exclude].
       change((extract 6 2(low 32 word)!=zeros 5)=true)in Exclude.
       rewrite(extracted_low 6 2 word (Logic.eq_refl true))Field eqxx in Exclude. discriminate Exclude.
Qed.
Local Opaque DUTClassMaskConditions.DUTClassMaskConditions.entries0 DUTClassMaskConditions.DUTClassMaskConditions.entries1 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table.
Theorem actual_not_fu3 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 ordinary_c_word(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 DUTFUPriorityLane0.DUTFUPriorityLane0.value_50655(ActualRegisterLane.ActualRegisterLane.lane_store view)<>from_nat 3 3.
Proof.
 move=>Compressed FU.
 have Raw:=DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view.
 have CWord:ordinary_c_word(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { move:Compressed. rewrite Raw. unfold ordinary_c_word.
   rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:32<=64)). exact(fun X=>X). }
 have[row[Member[Guard Legal]]]:=Compressed.
 have Cert:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_cert Member.
 move/andP:Cert=>[/andP[Bound Same] Non3].
 have Entry:=selected_member row Member.
 have Width:size(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite Raw ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have G:=Guard. move/andP:G=>[Match Exclusion].
 have Positive:=same_matches row(selected row) _ Entry Width Same Match.
 have Value:=DUTClassMaskConditions.DUTClassMaskConditions.actual_condition view false(selected row)Entry.
 change(Store.acc(DUTClassMaskConditions.DUTClassMaskConditions.condition_node(selected row))(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::DUTClassMaskConditions.DUTClassMaskConditions.matches(selected row)(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view))])in Value.
 rewrite -(DUTIMNormalFU3Actual.DUTIMNormalFU3Actual.matches_fit64 _ _) -Raw Positive in Value.
 have Disabled:forall guard,List.In guard DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.fu3_guards ->is_zero(Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { move=>guard InGuards.
   have Cover:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.fu3_entry_coverage InGuards.
   have[e[InEntries SameGuard]]:=@DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.has_list_exists DUTClassMaskConditions.DUTClassMaskConditions.entry(fun e=>DUTClassMaskConditions.DUTClassMaskConditions.condition_node e==guard)DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.fu3_entries Cover.
   move/eqP:SameGuard=>SameGuard.
   have Zero:=compressed_match_false _ e CWord InEntries.
   have Actual:=DUTClassMaskConditions.DUTClassMaskConditions.actual_condition view false e(DUTIMNormalFU3Actual.DUTIMNormalFU3Actual.fu3_entry_original e InEntries).
   change(Store.acc(DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::DUTClassMaskConditions.DUTClassMaskConditions.matches e(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view))])in Actual.
   rewrite Zero SameGuard in Actual. by rewrite Actual. }
 have No3:forall r,List.In r DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table ->DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r=DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU3 ->is_zero(Store.acc(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { move=>r InTable Kind. apply Disabled. unfold DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.fu3_guards.
   apply List.in_map_iff. exists r. split;first reflexivity.
   apply List.filter_In. split;first exact InTable. by rewrite Kind. }
 have Live:exists r,List.In r DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table /\DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r<>DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU3 /\is_zero(Store.acc(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { have InGuards:=LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ Non3.
   unfold DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.non3_guards in InGuards. apply List.in_map_iff in InGuards.
   destruct InGuards as[r[SameGuard InFiltered]]. apply List.filter_In in InFiltered.
   destruct InFiltered as[InTable Kind]. exists r. split;first exact InTable. split.
   - destruct(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r);try discriminate;contradiction.
   - by rewrite SameGuard Value. }
 apply(DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.no_default_fu3 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table(ActualRegisterLane.ActualRegisterLane.lane_store view)No3 Live).
 by rewrite -DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_table_fold.
Qed.
End DUTIMCLegalCompressedNormalFU.
