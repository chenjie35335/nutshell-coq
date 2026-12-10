From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require CBasicImmediateSelection CRegisterAddReferenceExclusion ReferenceInstructionNormalization ReferenceImmediateMuxSemantics ReferenceRFStandardSourceLeaves.
Module CBasicImmediateReferenceSelection.
Module O:=CBasicImmediateSelection.CBasicImmediateSelection.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module G:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module E:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Definition row op:=match op with O.CADDI=>B.row_26383|O.CLI=>B.row_26604|O.CLUI=>B.row_26510 end.
Definition guard op:=B.class_id(row op).
Lemma row_member op:List.In(row op)B.all_rows.
Proof. destruct op;unfold B.all_rows;[do 50 right|do 52 right|do 51 right];left;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma selected_compare op:
 is_zero(Store.acc(guard op)(L.lane_store view))=false ->
 is_zero(Store.acc(B.guard_id(row op))(L.lane_store view))=false.
Proof. exact(CRegisterAddReferenceExclusion.CRegisterAddReferenceExclusion.compare_active view(row op)(row_member op)). Qed.
Lemma selected_partner op:
 is_zero(Store.acc(guard op)(L.lane_store view))=false ->
 is_zero(Store.acc(match op with O.CADDI=>40444%num|O.CLI=>40428%num|O.CLUI=>40432%num end)(L.lane_store view))=false.
Proof.
 move=>Active.
 have Shape:B.and_other(row op)=Some(match op with O.CADDI=>40444%num|O.CLI=>40428%num|O.CLUI=>40432%num end) by destruct op;reflexivity.
 have Pending:List.In(B.class_statement(row op))(B.row_statements(row op)).
 { unfold B.row_statements. rewrite Shape. right;right;left;reflexivity. }
 unfold B.class_statement in Pending. rewrite Shape in Pending.
 have Equation:=B.node_equation view(row op)_ _(row_member op)Pending.
 have TL:=G.actual_type(row op)view(B.guard_id(row op))(row_member op)(or_introl Logic.eq_refl).
 have TR:=G.actual_type(row op)view _ (row_member op)ltac:(unfold B.type_targets;rewrite Shape;right;right;left;reflexivity).
 exact(proj2(ActualBooleanAndFactors.ActualBooleanAndFactors.active_factors view _ _ _ TL TR Equation Active)).
Qed.
Lemma caddi_rd_compare:
 is_zero(Store.acc(guard O.CADDI)(L.lane_store view))=false ->is_zero(Store.acc 40447%num(L.lane_store view))=false.
Proof.
 move=>Active. have Both:=selected_partner O.CADDI Active.
 have N1:=E.equation view(187,29)40447%num _ Logic.eq_refl Logic.eq_refl.
 have N2:=E.equation view(187,33)40446%num _ Logic.eq_refl Logic.eq_refl.
 have[T1 _]:=P.node_legacy choices phase[::]_ _ _ _ N1 Logic.eq_refl.
 have[T2 _]:=P.node_legacy choices phase[::]_ _ _ _ N2 Logic.eq_refl.
 exact(proj1(ActualBooleanAndFactors.ActualBooleanAndFactors.active_factors view _ _ _ T1 T2 (E.equation view(187,34)40444%num _ Logic.eq_refl Logic.eq_refl)Both)).
Qed.
Lemma clui_rd_compare:
 is_zero(Store.acc(guard O.CLUI)(L.lane_store view))=false ->is_zero(Store.acc 40439%num(L.lane_store view))=false.
Proof.
 move=>Active. have Both:=selected_partner O.CLUI Active.
 have N0:=E.equation view(187,43)40440%num _ Logic.eq_refl Logic.eq_refl.
 have N1:=E.equation view(187,45)40439%num _ Logic.eq_refl Logic.eq_refl.
 have N2:=E.equation view(187,50)40434%num _ Logic.eq_refl Logic.eq_refl.
 have[T0 _]:=P.node_legacy choices phase[::]_ _ _ _ N0 Logic.eq_refl.
 have[T1 _]:=P.node_legacy choices phase[::]_ _ _ _ N1 Logic.eq_refl.
 have[T2 _]:=P.node_legacy choices phase[::]_ _ _ _ N2 Logic.eq_refl.
 have Inner:=E.equation view(187,46)40435%num _ Logic.eq_refl Logic.eq_refl.
 have[TI _]:=P.node_legacy choices phase[::]_ _ _ _ Inner Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TI. rewrite T0 T1 in TI.
 have RD:=proj1(ActualBooleanAndFactors.ActualBooleanAndFactors.active_factors view _ _ _ TI T2 (E.equation view(187,51)40432%num _ Logic.eq_refl Logic.eq_refl)Both).
 exact(proj2(ActualBooleanAndFactors.ActualBooleanAndFactors.active_factors view _ _ _ T0 T1 Inner RD)).
Qed.
Lemma caddi_rd_nonzero:
 is_zero(Store.acc(guard O.CADDI)(L.lane_store view))=false ->extract 11 7(Store.acc 14936%num(L.lane_store view))!=zeros 5.
Proof.
 move=>Active. have On:=caddi_rd_compare Active.
 have N:=E.equation view(187,28)40451%num _ Logic.eq_refl Logic.eq_refl.
 have[T _]:=P.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (E.equation view(187,29)40447%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite T P.value_ref P.value_literal in Value.
 have Field:=ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40451%num 14936%num 11 7(187,28)Logic.eq_refl Logic.eq_refl.
 apply/negP. move/eqP=>Zero. rewrite Field Zero in Value.
 change(Store.acc 40447%num(L.lane_store view)=[::false])in Value.
 rewrite Value in On. discriminate On.
Qed.
Lemma clui_rd_not_two:
 is_zero(Store.acc(guard O.CLUI)(L.lane_store view))=false ->extract 11 7(Store.acc 14936%num(L.lane_store view))!=from_nat 5 2.
Proof.
 move=>Active. have On:=clui_rd_compare Active.
 have N:=E.equation view(187,44)40441%num _ Logic.eq_refl Logic.eq_refl.
 have[T _]:=P.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (E.equation view(187,45)40439%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite T P.value_ref P.value_literal in Value.
 have Field:=ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40441%num 14936%num 11 7(187,44)Logic.eq_refl Logic.eq_refl.
 apply/negP. move/eqP=>Two. rewrite Field Two in Value.
 change(Store.acc 40439%num(L.lane_store view)=[::false])in Value.
 rewrite Value in On. discriminate On.
Qed.
Theorem active_instruction op:
 is_zero(Store.acc(guard op)(L.lane_store view))=false ->
 is_zero(Store.acc 9772%num(L.lane_store view))=false /\Store.acc 14936%num(L.lane_store view)=Store.acc 9773%num(L.lane_store view).
Proof.
 move=>Selected. have Compare:=selected_compare op Selected.
 have Match:=G.selected_pattern(row op)view(row_member op)Compare.
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view.
 change(Store.acc 14936%num(L.lane_store view)=if is_zero(Store.acc 9772%num(L.lane_store view))then zeros 32 else if ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(L.lane_store view)then from_nat 32 19 else Store.acc 9773%num(L.lane_store view))in Decode.
 case Valid:(is_zero(Store.acc 9772%num(L.lane_store view)))in Decode.
 - rewrite Decode in Match. destruct op;vm_compute in Match;discriminate Match.
 - split;first exact Valid.
   case Blocked:(ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(L.lane_store view))in Decode;last exact Decode.
   rewrite Decode in Match. destruct op;vm_compute in Match;discriminate Match.
Qed.
End Actual.
Lemma from_low_match op word:
 andB(low 32 word)(G.mask32(row op))=G.literal32(row op) ->
 RVCInstructionPatterns.RVCInstructionPatterns.matches(O.row op)word.
Proof.
 move=>Match. unfold RVCInstructionPatterns.RVCInstructionPatterns.matches. apply/eqP.
 have Mask:RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(O.row op))=zext 32(G.mask32(row op))by destruct op;reflexivity.
 have Literal:RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(O.row op))=zext 32(G.literal32(row op))by destruct op;reflexivity.
 have Width:size(G.mask32(row op))=32 by destruct op;reflexivity.
 rewrite Mask Literal DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have Total:size(zext 32(G.mask32(row op)))=64 by rewrite size_zext Width.
 have Keep:low 64(zext 32(G.mask32(row op)))=zext 32(G.mask32(row op)) by rewrite -{1}Total low_size.
 rewrite Keep(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 word(G.mask32(row op))Width)Match. reflexivity.
Qed.
Theorem selected_raw_pattern {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(guard op)(L.lane_store view))=false ->O.pattern op(Store.acc 9773%num(L.lane_store view)).
Proof.
 move=>Active. have Match:=G.selected_pattern(row op)view(row_member op)(selected_compare view op Active).
 have[_ Decode]:=active_instruction view op Active. rewrite Decode in Match.
 have Pure:=from_low_match op _ Match.
 unfold O.pattern,RVCInstructionPatterns.RVCInstructionPatterns.class_guard. rewrite Pure.
 destruct op.
 - have RD:=caddi_rd_nonzero view Active. by rewrite Decode in RD.
 - reflexivity.
 - have RD:=clui_rd_not_two view Active. by rewrite Decode in RD.
Qed.
End CBasicImmediateReferenceSelection.
