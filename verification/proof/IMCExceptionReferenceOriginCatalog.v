From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require RVCInstructionPatterns DecoderMaskExtract DecoderMaskProjection FrontendIMCLegalInstructionDomain.

Module IMCExceptionReferenceOriginCatalogFields.
Local Notation class_guard := RVCInstructionPatterns.RVCInstructionPatterns.class_guard.
Definition old_mask row := low 16 (RVCInstructionPatterns.RVCInstructionPatterns.mask
 (RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row)).
Definition old_value row := low 16 (RVCInstructionPatterns.RVCInstructionPatterns.literal
 (RVCInstructionPatterns.RVCInstructionPatterns.at_pattern row)).
Definition encoded word := low 32 (low 16 word).
Definition half word := low 16 word.
Definition imm_off h := extract 12 12 h=zeros 1 /\ extract 6 2 h=zeros 5.
Definition source row word := class_guard row (encoded word)=true /\
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.legal row (encoded word)=true /\ FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.hint row (encoded word)=true.
Lemma class_match row word : source row word ->
 andB (half word) (old_mask row)=old_value row.
Proof.
 unfold source, encoded, class_guard, RVCInstructionPatterns.RVCInstructionPatterns.matches.
 move=>[/andP [/eqP Match _] _].
 have L:=f_equal (low 16) Match.
 have A:16<=64 by reflexivity. have B:16<=32 by reflexivity.
 rewrite (low_low _ A) DecoderMaskProjection.DecoderMaskProjection.low_andB
  (low_low _ B) (low_low _ (leqnn 16)) in L.
 exact (Logic.eq_sym L).
Qed.
Lemma extract_encoded hi lo word : hi+1<=32 ->
 extract hi lo (encoded word)=extract hi lo (half word).
Proof. move=>Bound. by rewrite /encoded /extract (low_low _ Bound). Qed.
Lemma nonzero_imm word : FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.nzimm (encoded word)=true -> ~imm_off (half word).
Proof.
 unfold FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.nzimm. rewrite (extract_encoded 6 2 word Logic.eq_refl)
   (extract_encoded 12 12 word Logic.eq_refl). move/eqP=>Ne [H L].
 apply Ne. by rewrite L H.
Qed.
Lemma zero_imm word : (~~FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.nzimm (encoded word))=true -> imm_off (half word).
Proof.
 unfold FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.nzimm. rewrite negbK (extract_encoded 6 2 word Logic.eq_refl)
   (extract_encoded 12 12 word Logic.eq_refl). move/eqP=>Eq.
 have A:=f_equal (take 5) Eq. have B:=f_equal (drop 5) Eq.
 have Len:size (extract 6 2 (half word))= 5 by rewrite size_extract.
 rewrite take_size_cat in A; last exact Len. rewrite drop_size_cat in B; last exact Len.
 exact (conj B A).
Qed.
Lemma zero_rd word : (~~FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.rd_nonzero (encoded word))=true -> extract 11 7 (half word)=zeros 5.
Proof. unfold FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.rd_nonzero. rewrite negbK (extract_encoded 11 7 word Logic.eq_refl). by move/eqP. Qed.
Lemma class_extra row word : source row word ->
 RVCInstructionPatterns.RVCInstructionPatterns.exclusion row (encoded word)=true.
Proof. by move=>[/andP [_ Ex] _]. Qed.

Lemma assemble (a:bits) : size a= 16 ->
 extract 1 0 a ++ extract 6 2 a ++ extract 11 7 a ++ extract 12 12 a ++ extract 15 13 a = a.
Proof.
 destruct a as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 [|b7 [|b8 [|b9 [|b10 [|b11 [|b12 [|b13 [|b14 [|b15 [|b16 tail]]]]]]]]]]]]]]]]]; move=>Len; try discriminate Len; reflexivity.
Qed.
Lemma fields a b : size a= 16 -> size b= 16 ->
 extract 1 0 a=extract 1 0 b ->
 extract 6 2 a=extract 6 2 b ->
 extract 11 7 a=extract 11 7 b ->
 extract 12 12 a=extract 12 12 b ->
 extract 15 13 a=extract 15 13 b -> a=b.
Proof.
 move=>A B P Q R S T. have E:=assemble a A.
 rewrite P Q R S T (assemble b B) in E. exact (Logic.eq_sym E).
Qed.
Lemma retained hi lo word row m v :
 andB (half word) (old_mask row)=old_value row ->
 extract hi lo (old_mask row)=extract hi lo m ->
 extract hi lo (old_value row)=extract hi lo v ->
 extract hi lo (andB (half word) m)=extract hi lo v.
Proof.
 move=>Match Mask Value. rewrite -Value -Match !DecoderMaskExtract.DecoderMaskExtract.extract_andB Mask.
 reflexivity.
Qed.
Lemma zero_field hi lo word m v :
 extract hi lo (half word)=zeros (hi-lo+1) ->
 extract hi lo v=zeros (hi-lo+1) ->
 extract hi lo (andB (half word) m)=extract hi lo v.
Proof.
 move=>Off Value. rewrite DecoderMaskExtract.DecoderMaskExtract.extract_andB Off Value.
 have Z:=and0B (extract hi lo m). rewrite size_extract in Z. exact Z.
Qed.
Lemma zero_mask hi lo word m v :
 extract hi lo m=zeros (hi-lo+1) ->
 extract hi lo v=zeros (hi-lo+1) ->
 extract hi lo (andB (half word) m)=extract hi lo v.
Proof.
 move=>Off Value. rewrite DecoderMaskExtract.DecoderMaskExtract.extract_andB Off Value.
 have Z:=andB0 (extract hi lo (half word)). rewrite size_extract in Z. exact Z.
Qed.
Definition omitted:=[::6;8;10;11;12;23;27;30].
Lemma rows row word : row<>5 -> source row word -> List.In row omitted.
Proof.
 move=>N [_ [_ H]]. destruct row as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|row]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]; try discriminate H; try (exfalso; apply N; reflexivity);
 unfold omitted; simpl; tauto.
Qed.
End IMCExceptionReferenceOriginCatalogFields.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require IMCExceptionReferenceOriginRaw.
Module IMCExceptionReferenceOriginCatalog.
Import IMCExceptionReferenceOriginCatalogFields.
Import IMCExceptionReferenceOriginHints.IMCExceptionReferenceOriginHints.
Import IMCExceptionReferenceOriginRaw.IMCExceptionReferenceOriginRaw.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Local Opaque Store.acc.
Lemma row_6 word : source 6 word -> exists f,hint f (half word).
Proof.
 move=>S. have M:=class_match _ _ S. have Ex:=class_extra _ _ S.
 have [_ [L H]]:=S.
 have [Top Bottom]:=zero_imm word H.
 change ((extract 11 7 (encoded word)!=zeros 5)=true) in Ex.
 rewrite (extract_encoded 11 7 word Logic.eq_refl) in Ex. move/eqP:Ex=>Ex.
 exists AddiZero. split; last exact Ex.
 apply fields; [by rewrite size_andB /half size_low mask_size|reflexivity| | | | | ].
 exact (retained 1 0 word 6 (mask AddiZero) (value AddiZero) M Logic.eq_refl Logic.eq_refl).
 exact (zero_field 6 2 word (mask AddiZero) (value AddiZero) Bottom Logic.eq_refl).
 exact (retained 11 7 word 6 (mask AddiZero) (value AddiZero) M Logic.eq_refl Logic.eq_refl).
 exact (zero_field 12 12 word (mask AddiZero) (value AddiZero) Top Logic.eq_refl).
 exact (retained 15 13 word 6 (mask AddiZero) (value AddiZero) M Logic.eq_refl Logic.eq_refl).
Qed.
Lemma row_8 word : source 8 word -> exists f,hint f (half word).
Proof.
 move=>S. have M:=class_match _ _ S. have Ex:=class_extra _ _ S.
 have [_ [L H]]:=S.
 have RD:=zero_rd word H.
 exists LiX0. split; last exact I.
 apply fields; [by rewrite size_andB /half size_low mask_size|reflexivity| | | | | ].
 exact (retained 1 0 word 8 (mask LiX0) (value LiX0) M Logic.eq_refl Logic.eq_refl).
 exact (retained 6 2 word 8 (mask LiX0) (value LiX0) M Logic.eq_refl Logic.eq_refl).
 exact (zero_field 11 7 word (mask LiX0) (value LiX0) RD Logic.eq_refl).
 exact (retained 12 12 word 8 (mask LiX0) (value LiX0) M Logic.eq_refl Logic.eq_refl).
 exact (retained 15 13 word 8 (mask LiX0) (value LiX0) M Logic.eq_refl Logic.eq_refl).
Qed.
Lemma row_10 word : source 10 word -> exists f,hint f (half word).
Proof.
 move=>S. have M:=class_match _ _ S. have Ex:=class_extra _ _ S.
 have [_ [L H]]:=S.
 have RD:=zero_rd word H.
 exists LuiX0. split; last exact (nonzero_imm word L).
 apply fields; [by rewrite size_andB /half size_low mask_size|reflexivity| | | | | ].
 exact (retained 1 0 word 10 (mask LuiX0) (value LuiX0) M Logic.eq_refl Logic.eq_refl).
 exact (retained 6 2 word 10 (mask LuiX0) (value LuiX0) M Logic.eq_refl Logic.eq_refl).
 exact (zero_field 11 7 word (mask LuiX0) (value LuiX0) RD Logic.eq_refl).
 exact (retained 12 12 word 10 (mask LuiX0) (value LuiX0) M Logic.eq_refl Logic.eq_refl).
 exact (retained 15 13 word 10 (mask LuiX0) (value LuiX0) M Logic.eq_refl Logic.eq_refl).
Qed.
Lemma row_11 word : source 11 word -> exists f,hint f (half word).
Proof.
 move=>S. have M:=class_match _ _ S. have Ex:=class_extra _ _ S.
 have [_ [L H]]:=S.
 have [Top Bottom]:=zero_imm word H.
 exists SrliZero. split; last exact I.
 apply fields; [by rewrite size_andB /half size_low mask_size|reflexivity| | | | | ].
 exact (retained 1 0 word 11 (mask SrliZero) (value SrliZero) M Logic.eq_refl Logic.eq_refl).
 exact (zero_field 6 2 word (mask SrliZero) (value SrliZero) Bottom Logic.eq_refl).
 exact (retained 11 7 word 11 (mask SrliZero) (value SrliZero) M Logic.eq_refl Logic.eq_refl).
 exact (zero_field 12 12 word (mask SrliZero) (value SrliZero) Top Logic.eq_refl).
 exact (retained 15 13 word 11 (mask SrliZero) (value SrliZero) M Logic.eq_refl Logic.eq_refl).
Qed.
Lemma row_12 word : source 12 word -> exists f,hint f (half word).
Proof.
 move=>S. have M:=class_match _ _ S. have Ex:=class_extra _ _ S.
 have [_ [L H]]:=S.
 have [Top Bottom]:=zero_imm word H.
 exists SraiZero. split; last exact I.
 apply fields; [by rewrite size_andB /half size_low mask_size|reflexivity| | | | | ].
 exact (retained 1 0 word 12 (mask SraiZero) (value SraiZero) M Logic.eq_refl Logic.eq_refl).
 exact (zero_field 6 2 word (mask SraiZero) (value SraiZero) Bottom Logic.eq_refl).
 exact (retained 11 7 word 12 (mask SraiZero) (value SraiZero) M Logic.eq_refl Logic.eq_refl).
 exact (zero_field 12 12 word (mask SraiZero) (value SraiZero) Top Logic.eq_refl).
 exact (retained 15 13 word 12 (mask SraiZero) (value SraiZero) M Logic.eq_refl Logic.eq_refl).
Qed.
Lemma row_23 word : source 23 word -> exists f,hint f (half word).
Proof.
 move=>S. have M:=class_match _ _ S. have Ex:=class_extra _ _ S.
 have [_ [L H]]:=S.
 change ((~~FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.rd_nonzero (encoded word)) || (~~FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.nzimm (encoded word))=true) in H.
 move/orP:H=>[Hr|Hi].
 - have RD:=zero_rd word Hr.
   exists SlliX0. split; last exact I.
   apply fields; [by rewrite size_andB /half size_low mask_size|reflexivity| | | | | ].
   exact (retained 1 0 word 23 (mask SlliX0) (value SlliX0) M Logic.eq_refl Logic.eq_refl).
   exact (retained 6 2 word 23 (mask SlliX0) (value SlliX0) M Logic.eq_refl Logic.eq_refl).
   exact (zero_field 11 7 word (mask SlliX0) (value SlliX0) RD Logic.eq_refl).
   exact (retained 12 12 word 23 (mask SlliX0) (value SlliX0) M Logic.eq_refl Logic.eq_refl).
   exact (retained 15 13 word 23 (mask SlliX0) (value SlliX0) M Logic.eq_refl Logic.eq_refl).
 - have [Top Bottom]:=zero_imm word Hi.
   exists SlliZero. split; last exact I.
   apply fields; [by rewrite size_andB /half size_low mask_size|reflexivity| | | | | ].
   exact (retained 1 0 word 23 (mask SlliZero) (value SlliZero) M Logic.eq_refl Logic.eq_refl).
   exact (zero_field 6 2 word (mask SlliZero) (value SlliZero) Bottom Logic.eq_refl).
   exact (retained 11 7 word 23 (mask SlliZero) (value SlliZero) M Logic.eq_refl Logic.eq_refl).
   exact (zero_field 12 12 word (mask SlliZero) (value SlliZero) Top Logic.eq_refl).
   exact (retained 15 13 word 23 (mask SlliZero) (value SlliZero) M Logic.eq_refl Logic.eq_refl).
Qed.
Lemma row_27 word : source 27 word -> exists f,hint f (half word).
Proof.
 move=>S. have M:=class_match _ _ S. have Ex:=class_extra _ _ S.
 have [_ [L H]]:=S.
 have RD:=zero_rd word H.
 change ((extract 6 2 (encoded word)!=zeros 5)=true) in Ex.
 rewrite (extract_encoded 6 2 word Logic.eq_refl) in Ex. move/eqP:Ex=>Ex.
 exists MoveOrAddX0. split; last exact Ex.
 apply fields; [by rewrite size_andB /half size_low mask_size|reflexivity| | | | | ].
 exact (retained 1 0 word 27 (mask MoveOrAddX0) (value MoveOrAddX0) M Logic.eq_refl Logic.eq_refl).
 exact (retained 6 2 word 27 (mask MoveOrAddX0) (value MoveOrAddX0) M Logic.eq_refl Logic.eq_refl).
 exact (zero_field 11 7 word (mask MoveOrAddX0) (value MoveOrAddX0) RD Logic.eq_refl).
 exact (zero_mask 12 12 word (mask MoveOrAddX0) (value MoveOrAddX0) Logic.eq_refl Logic.eq_refl).
 exact (retained 15 13 word 27 (mask MoveOrAddX0) (value MoveOrAddX0) M Logic.eq_refl Logic.eq_refl).
Qed.
Lemma row_30 word : source 30 word -> exists f,hint f (half word).
Proof.
 move=>S. have M:=class_match _ _ S. have Ex:=class_extra _ _ S.
 have [_ [L H]]:=S.
 have RD:=zero_rd word H.
 change ((extract 6 2 (encoded word)!=zeros 5)=true) in Ex.
 rewrite (extract_encoded 6 2 word Logic.eq_refl) in Ex. move/eqP:Ex=>Ex.
 exists MoveOrAddX0. split; last exact Ex.
 apply fields; [by rewrite size_andB /half size_low mask_size|reflexivity| | | | | ].
 exact (retained 1 0 word 30 (mask MoveOrAddX0) (value MoveOrAddX0) M Logic.eq_refl Logic.eq_refl).
 exact (retained 6 2 word 30 (mask MoveOrAddX0) (value MoveOrAddX0) M Logic.eq_refl Logic.eq_refl).
 exact (zero_field 11 7 word (mask MoveOrAddX0) (value MoveOrAddX0) RD Logic.eq_refl).
 exact (zero_mask 12 12 word (mask MoveOrAddX0) (value MoveOrAddX0) Logic.eq_refl Logic.eq_refl).
 exact (retained 15 13 word 30 (mask MoveOrAddX0) (value MoveOrAddX0) M Logic.eq_refl Logic.eq_refl).
Qed.
Theorem omitted_hint row word : row<>5 -> source row word -> exists f,hint f (half word).
Proof.
 move=>N S. have Member:=rows row word N S.
 unfold omitted in Member.
 move:Member=>[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst row.
 - exact (row_6 word S).
 - exact (row_8 word S).
 - exact (row_10 word S).
 - exact (row_11 word S).
 - exact (row_12 word S).
 - exact (row_23 word S).
 - exact (row_27 word S).
 - exact (row_30 word S).
Qed.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Theorem raw_hint_row row :
 Store.acc 9626%num s=[::true;true] ->
 is_zero (Store.acc 9772%num s)=false ->
 row<>5 -> source row (Store.acc 9773%num s) ->
 Store.acc 14810%num s=[::true] /\ Store.acc 14917%num s=from_nat 6 2.
Proof.
 move=>M V N S. have [f H]:=omitted_hint _ _ N S.
 exact (raw_hint view f M V H).
Qed.
End Actual.
Print Assumptions omitted_hint.
Print Assumptions raw_hint_row.
End IMCExceptionReferenceOriginCatalog.
