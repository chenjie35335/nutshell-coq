From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require CEBreakCaptureFunction DUTIMNonBRUFunctionActual IMCPCExpectedCursorLedger DUTIMCLegalCompressedNormalFU RVCFamilyGuards RVCGuardLow32 DecoderMaskExtract DUTBitwiseFunctionSelection CSRRegisterSourceKindRoute DUTIMNonBRUFunctionTables DUTIMNormalFU3Tables DUTIMNormalFU3Matches DUTIMCSRMaskExclusion FrontendIMInstructionDomain DUTRawRegisterIndex DecoderMaskDisjoint DecoderMaskProjection ParameterizedRFTransitionCone.
Module DUTIMCNonBRUFunctionActual.

















Local Opaque NutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp Store.acc.
Local Opaque NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries0 NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries1 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Definition control_rows:=[::20;21;22;26;29].
Definition rows:=List.filter(fun row=>row \notin control_rows)FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.c_rows.
Definition exceptional row e:=((row==27)&&(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e==50843%num))||((row==30)&&(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e==50849%num)).
Lemma disjoint_cert:all(fun row=>all(fun e=>
 (andB(low 32(RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row)))(low 32(NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.mask64 e)) !=
 andB(low 32(NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.literal64 e))(low 32(RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row))))||exceptional row e)NutProof.DUTIMNonBRUFunctionTables.DUTIMNonBRUFunctionTables.entries)rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma rs2_fields:all(fun e=> ((NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e!=50843%num)&&(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e!=50849%num))||
 ((extract 6 2(NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.mask64 e)==ones 5)&&(extract 6 2(NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.literal64 e)==zeros 5)))NutProof.DUTIMNonBRUFunctionTables.DUTIMNonBRUFunctionTables.entries=true.
Proof. vm_compute;reflexivity. Qed.
Lemma bru_parts a b c d e:(d||e)||(b||c||a)=false ->
 a=false /\b=false /\c=false /\d=false /\e=false.
Proof. by destruct a,b,c,d,e;try discriminate;repeat split. Qed.
Local Opaque RVCInstructionPatterns.RVCInstructionPatterns.patterns RVCInstructionPatterns.RVCInstructionPatterns.at_pattern RVCInstructionPatterns.RVCInstructionPatterns.matches.
Lemma compressed_nonbru word:
 low 2 word!=ones 2 ->NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru word=false ->
 NutProof.RVCFamilyGuards.RVCFamilyGuards.guard NutProof.RVCFamilyGuards.RVCFamilyGuards.C_J word=false /\ NutProof.RVCFamilyGuards.RVCFamilyGuards.guard NutProof.RVCFamilyGuards.RVCFamilyGuards.C_BEQZ word=false /\ NutProof.RVCFamilyGuards.RVCFamilyGuards.guard NutProof.RVCFamilyGuards.RVCFamilyGuards.C_BNEZ word=false /\ NutProof.RVCFamilyGuards.RVCFamilyGuards.guard NutProof.RVCFamilyGuards.RVCFamilyGuards.C_JR word=false /\ NutProof.RVCFamilyGuards.RVCFamilyGuards.guard NutProof.RVCFamilyGuards.RVCFamilyGuards.C_JALR word=false.
Proof.
 move=>Encoding NonBRU.
 have KindFalse:NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_bru word=false.
 { unfold NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_bru. rewrite orbC.
   move:NonBRU. unfold NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru,NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_branch,NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jal,NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr,NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary.
   by rewrite(negbTE Encoding). }
 exact(bru_parts (NutProof.RVCFamilyGuards.RVCFamilyGuards.guard NutProof.RVCFamilyGuards.RVCFamilyGuards.C_J word)(NutProof.RVCFamilyGuards.RVCFamilyGuards.guard NutProof.RVCFamilyGuards.RVCFamilyGuards.C_BEQZ word)(NutProof.RVCFamilyGuards.RVCFamilyGuards.guard NutProof.RVCFamilyGuards.RVCFamilyGuards.C_BNEZ word)(NutProof.RVCFamilyGuards.RVCFamilyGuards.guard NutProof.RVCFamilyGuards.RVCFamilyGuards.C_JR word)(NutProof.RVCFamilyGuards.RVCFamilyGuards.guard NutProof.RVCFamilyGuards.RVCFamilyGuards.C_JALR word) KindFalse).
Qed.
Lemma guard_C_J word:
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard 20(low 32 word)=true ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.legal 20(low 32 word)=true ->NutProof.RVCFamilyGuards.RVCFamilyGuards.guard NutProof.RVCFamilyGuards.RVCFamilyGuards.C_J word=true.
Proof.
 move=>/andP[Match Exclusion] Legal.
 rewrite -(RVCGuardLow32.RVCGuardLow32.guard_low32 NutProof.RVCFamilyGuards.RVCFamilyGuards.C_J word).
 unfold NutProof.RVCFamilyGuards.RVCFamilyGuards.guard,NutProof.RVCFamilyGuards.RVCFamilyGuards.row,NutProof.RVCFamilyGuards.RVCFamilyGuards.legal_fields.
 by rewrite andbT.
Qed.
Lemma guard_C_BEQZ word:
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard 21(low 32 word)=true ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.legal 21(low 32 word)=true ->NutProof.RVCFamilyGuards.RVCFamilyGuards.guard NutProof.RVCFamilyGuards.RVCFamilyGuards.C_BEQZ word=true.
Proof.
 move=>/andP[Match Exclusion] Legal.
 rewrite -(RVCGuardLow32.RVCGuardLow32.guard_low32 NutProof.RVCFamilyGuards.RVCFamilyGuards.C_BEQZ word).
 unfold NutProof.RVCFamilyGuards.RVCFamilyGuards.guard,NutProof.RVCFamilyGuards.RVCFamilyGuards.row,NutProof.RVCFamilyGuards.RVCFamilyGuards.legal_fields.
 by rewrite andbT.
Qed.
Lemma guard_C_BNEZ word:
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard 22(low 32 word)=true ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.legal 22(low 32 word)=true ->NutProof.RVCFamilyGuards.RVCFamilyGuards.guard NutProof.RVCFamilyGuards.RVCFamilyGuards.C_BNEZ word=true.
Proof.
 move=>/andP[Match Exclusion] Legal.
 rewrite -(RVCGuardLow32.RVCGuardLow32.guard_low32 NutProof.RVCFamilyGuards.RVCFamilyGuards.C_BNEZ word).
 unfold NutProof.RVCFamilyGuards.RVCFamilyGuards.guard,NutProof.RVCFamilyGuards.RVCFamilyGuards.row,NutProof.RVCFamilyGuards.RVCFamilyGuards.legal_fields.
 by rewrite andbT.
Qed.
Lemma guard_C_JR word:
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard 26(low 32 word)=true ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.legal 26(low 32 word)=true ->NutProof.RVCFamilyGuards.RVCFamilyGuards.guard NutProof.RVCFamilyGuards.RVCFamilyGuards.C_JR word=true.
Proof.
 move=>/andP[Match Exclusion] Legal.
 rewrite -(RVCGuardLow32.RVCGuardLow32.guard_low32 NutProof.RVCFamilyGuards.RVCFamilyGuards.C_JR word).
 unfold NutProof.RVCFamilyGuards.RVCFamilyGuards.guard,NutProof.RVCFamilyGuards.RVCFamilyGuards.row,NutProof.RVCFamilyGuards.RVCFamilyGuards.legal_fields.
 apply/andP;split;[exact Match|exact Legal].
Qed.
Lemma guard_C_JALR word:
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard 29(low 32 word)=true ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.legal 29(low 32 word)=true ->NutProof.RVCFamilyGuards.RVCFamilyGuards.guard NutProof.RVCFamilyGuards.RVCFamilyGuards.C_JALR word=true.
Proof.
 move=>/andP[Match Exclusion] Legal.
 rewrite -(RVCGuardLow32.RVCGuardLow32.guard_low32 NutProof.RVCFamilyGuards.RVCFamilyGuards.C_JALR word).
 unfold NutProof.RVCFamilyGuards.RVCFamilyGuards.guard,NutProof.RVCFamilyGuards.RVCFamilyGuards.row,NutProof.RVCFamilyGuards.RVCFamilyGuards.legal_fields.
 apply/andP;split;[exact Match|exact Legal].
Qed.
Local Opaque NutProof.RVCFamilyGuards.RVCFamilyGuards.guard RVCInstructionPatterns.RVCInstructionPatterns.class_guard FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.legal.
Lemma exclude_control word row:
 (NutProof.RVCFamilyGuards.RVCFamilyGuards.guard NutProof.RVCFamilyGuards.RVCFamilyGuards.C_J word=false /\ NutProof.RVCFamilyGuards.RVCFamilyGuards.guard NutProof.RVCFamilyGuards.RVCFamilyGuards.C_BEQZ word=false /\ NutProof.RVCFamilyGuards.RVCFamilyGuards.guard NutProof.RVCFamilyGuards.RVCFamilyGuards.C_BNEZ word=false /\ NutProof.RVCFamilyGuards.RVCFamilyGuards.guard NutProof.RVCFamilyGuards.RVCFamilyGuards.C_JR word=false /\ NutProof.RVCFamilyGuards.RVCFamilyGuards.guard NutProof.RVCFamilyGuards.RVCFamilyGuards.C_JALR word=false) ->
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard row(low 32 word)=true ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.legal row(low 32 word)=true ->
 row \notin control_rows.
Proof.
 move=>[NoJ[NoBEQ[NoBNE[NoJR NoJALR]]]] Guard Legal.
 apply/negP=>Inside.
 have InList:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Inside.
 cbn[control_rows List.In]in InList.
 destruct InList as[Same|[Same|[Same|[Same|[Same|Absent]]]]];try contradiction;subst row.
 - have K:=guard_C_J word Guard Legal. by rewrite K in NoJ.
 - have K:=guard_C_BEQZ word Guard Legal. by rewrite K in NoBEQ.
 - have K:=guard_C_BNEZ word Guard Legal. by rewrite K in NoBNE.
 - have K:=guard_C_JR word Guard Legal. by rewrite K in NoJR.
 - have K:=guard_C_JALR word Guard Legal. by rewrite K in NoJALR.

Qed.
Lemma keep_noncontrol row:
 List.In row FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.c_rows ->
 row \notin control_rows ->List.In row rows.
Proof.
 intros member keep.
 exact(proj2(@List.filter_In nat (fun r=>r \notin control_rows) row FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.c_rows)(conj member keep)).
Qed.
Lemma noncontrol word row:
 low 2 word!=ones 2 ->NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru word=false ->
 List.In row FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.c_rows ->
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard row(low 32 word)=true ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.legal row(low 32 word)=true ->List.In row rows.
Proof.
 move=>Encoding NonBRU Member Guard Legal.
 exact(keep_noncontrol row Member(exclude_control word row(compressed_nonbru word Encoding NonBRU)Guard Legal)).
Qed.
Local Transparent RVCInstructionPatterns.RVCInstructionPatterns.class_guard FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.legal.
Lemma compressed_match_false word e:
 low 2 word!=ones 2 ->NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru word=false ->NutProof.DUTIMCLegalCompressedNormalFU.DUTIMCLegalCompressedNormalFU.ordinary_c_word word ->List.In e NutProof.DUTIMNonBRUFunctionTables.DUTIMNonBRUFunctionTables.entries ->NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches e word=false.
Proof.
 move=>Encoding NonBRU [row[Member[Guard Legal]]]Entry.
 have Row:=noncontrol word row Encoding NonBRU Member Guard Legal.
 have Pattern:=NutProof.DUTIMCLegalCompressedNormalFU.DUTIMCLegalCompressedNormalFU.match_low row word(proj1(andP Guard)).
 have Cert:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ disjoint_cert Row.
 have CertE:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Cert Entry.
 case Selected:(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches e word);last reflexivity.
 move/eqP:Selected=>Selected. change(NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.literal64 e=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(andB word(NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.mask64 e)))in Selected.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in Selected.
 have Other:=f_equal(low 32)Selected.
 rewrite(low_low _(Logic.eq_refl true:32<=64))DecoderMaskProjection.DecoderMaskProjection.low_andB in Other.
 move/orP:CertE=>[Different|Exceptional].
 - have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32 word)(low 32(RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row)))(low 32(NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.mask64 e))(size_low _ _)(size_low _ _)(size_low _ _).
   rewrite -Pattern -Other in Cross. by rewrite Cross eqxx in Different.
 - have Fields:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ rs2_fields Entry.
   move/orP:Exceptional=>[/andP[/eqP Same /eqP Node]|/andP[/eqP Same /eqP Node]];subst row.
   all:rewrite Node !eqxx /= in Fields.
   all:move/andP:Fields=>[/eqP Mask /eqP Literal].
   all:have Field:=DecoderMaskExtract.DecoderMaskExtract.fitted_masked_match_field 6 2 64 word _ _ (Logic.eq_refl true)Mask Selected.
   all:rewrite Literal in Field;move/andP:Guard=>[_ Exclude].
   all:change((extract 6 2(low 32 word)!=zeros 5)=true)in Exclude.
   all:rewrite(NutProof.DUTIMCLegalCompressedNormalFU.DUTIMCLegalCompressedNormalFU.extracted_low 6 2 word(Logic.eq_refl true))Field eqxx in Exclude;discriminate Exclude.
Qed.
Theorem actual_normal {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 low 2(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))!=ones 2 ->
 NutProof.DUTIMCLegalCompressedNormalFU.DUTIMCLegalCompressedNormalFU.ordinary_c_word(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 nth false(DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49952(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))4=false.
Proof.
 move=>Encoding IM NonBRU. apply NutProof.DUTIMNonBRUFunctionTables.DUTIMNonBRUFunctionTables.value_49952_clear. move=>guard InGuard.
 have Cover:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.DUTIMNonBRUFunctionTables.DUTIMNonBRUFunctionTables.coverage InGuard.
 have[e[Entry Same]]:=@NutProof.DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.has_list_exists NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entry(fun e=>NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e==guard)NutProof.DUTIMNonBRUFunctionTables.DUTIMNonBRUFunctionTables.entries Cover.
 move/eqP:Same=>Same.
 have Raw:=DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view.
 have CodeSame:low 32(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=low 32(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by rewrite -Raw.
 have Zero:=compressed_match_false _ e Encoding NonBRU IM Entry.
 have Actual:=NutProof.DUTClassMaskConditions.DUTClassMaskConditions.actual_condition view false e(DUTIMNonBRUFunctionActual.DUTIMNonBRUFunctionActual.fu3_entry_original e Entry).
 change(Store.acc(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches e(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))])in Actual.
 rewrite -(DUTIMNonBRUFunctionActual.DUTIMNonBRUFunctionActual.matches_fit64 _ _) -Raw Zero Same in Actual. by rewrite Actual.
Qed.
Theorem actual_input{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 low 2(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))!=ones 2 ->NutProof.DUTIMCLegalCompressedNormalFU.DUTIMCLegalCompressedNormalFU.ordinary_c_word(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 nth false(firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 3346%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))4=false.
Proof.
 move=>Encoding IM NonBRU. have BaseBit:=actual_normal view Encoding IM NonBRU.
 have[BaseType[BaseSize BaseExpr]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49952 view.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ BaseSize)in BaseExpr.
 have Not88:(Store.acc 49952%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==from_nat 7 88)=false.
 { apply/eqP=>Same. rewrite -BaseExpr Same in BaseBit. discriminate BaseBit. }
 have Not90:(Store.acc 49952%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==from_nat 7 90)=false.
 { apply/eqP=>Same. rewrite -BaseExpr Same in BaseBit. discriminate BaseBit. }
 have E50008:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 6 (50008%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49999%num)) (@Econst VarOrder.T (Fuint 1) [:: true]))) Logic.eq_refl Logic.eq_refl.
 have E50007:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 7 (50007%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49999%num)) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]))) Logic.eq_refl Logic.eq_refl.
 have E50006:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 8 (50006%num) ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50008%num)) (@Eref VarOrder.T (50007%num)))) Logic.eq_refl Logic.eq_refl.
 have E50005:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 9 (50005%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49952%num)) (@Econst VarOrder.T (Fuint 7) [:: false; false; false; true; true; false; true]))) Logic.eq_refl Logic.eq_refl.
 have E50004:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 10 (50004%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (50006%num)) (@Eref VarOrder.T (50005%num)))) Logic.eq_refl Logic.eq_refl.
 have E49994:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.extra_equation view 11 (49994%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49952%num)) (@Econst VarOrder.T (Fuint 7) [:: false; true; false; true; true; false; true]))) Logic.eq_refl Logic.eq_refl.
 have Compare88:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.equal_right_node choices phase [::] _ _ (50005%num)(49952%num) 7(from_nat 7 88) Logic.eq_refl BaseSize BaseType E50005.
 have Compare90:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.equal_right_node choices phase [::] _ _ (49994%num)(49952%num) 7(from_nat 7 90) Logic.eq_refl BaseSize BaseType E49994.
 rewrite Not88 in Compare88. rewrite Not90 in Compare90.
 have [T08 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ E50008 Logic.eq_refl.
 have [T07 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ E50007 Logic.eq_refl.
 have [T06 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ E50006 Logic.eq_refl.
 have [T05 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ E50005 Logic.eq_refl.
 change(TE.vtyp(50008%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T08.
 change(TE.vtyp(50007%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T07.
 change(TE.vtyp(50005%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T05.
 cbn[LoFirrtl.type_of_fexpr] in T06. rewrite T08 T07 in T06.
 have [_ Band]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ E50004 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Band. cbn[LoFirrtl.type_of_fexpr] in Band. rewrite T06 T05 in Band.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Band.
 cbn[LoFirrtl.ebinop_op] in Band. rewrite !zext0 in Band.
 change(Store.acc(50004%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc(50006%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc(50005%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)))) in Band.
 rewrite Compare88 UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB andbF in Band.
 have [_ [FinalSize Final]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49908 view.
 rewrite (DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ FinalSize) /DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49908 /DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49990 Compare90 /DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_49992 Band in Final.
 cbn[is_zero] in Final. rewrite -BaseExpr in Final.
 have Same:Store.acc(49908%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc(49952%num)(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { destruct(is_zero(Store.acc(49991%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Final. }
 rewrite(CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.fitted_input_function view false).
 change(nth false(Store.acc 49908%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))4=false).
 by rewrite Same BaseExpr.
Qed.
Theorem actual_legal_input {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 low 2(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))!=ones 2 ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_word(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 nth false(firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 3346%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))4=false.
Proof.
 move=>Encoding Legal NonBRU.
 have[Ordinary|Break]:=NutProof.DUTIMCLegalCompressedNormalFU.DUTIMCLegalCompressedNormalFU.c_word_cases _ Legal.
 - exact(actual_input view Encoding Ordinary NonBRU).
 - by rewrite(CEBreakCaptureFunction.CEBreakCaptureFunction.actual_function_zero view Break).
Qed.
Lemma is_bru_low32 word:NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(low 32 word)=NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru word.
Proof.
 unfold NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru,NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_branch,NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jal,NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_jalr,NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary.
 rewrite(low_low _(Logic.eq_refl true:2<=32)).
 unfold IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode.
 unfold NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_branch,NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_jump,NutProof.IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_register_jump.
 by rewrite(low_low _(Logic.eq_refl true:7<=32))!RVCGuardLow32.RVCGuardLow32.guard_low32.
Qed.
End DUTIMCNonBRUFunctionActual.
