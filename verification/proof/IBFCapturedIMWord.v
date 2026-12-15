From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics FrontendIMInstructionDomain ReferenceIMCSRGuardExclusion ReferenceBitwiseGuardExclusion DecoderMaskProjection IBFOutputWordTypes DUTIBFAlignedAssume ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module IBFCapturedIMWord.








Lemma masks_low_two:all(fun r=>(low 2(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r)==ones 2)&&(low 2(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r)==[::true;true]))NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows=true.
Proof. vm_compute. reflexivity. Qed.
Lemma im_word_low_two word:NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word word->low 2 word=[::true;true].
Proof.
 move=>[row[Member Match]].
 have/andP[/eqP Mask /eqP Literal]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ masks_low_two Member.
 have Low:=DecoderMaskProjection.DecoderMaskProjection.masked_match_low 2(low 32 word)(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 row)(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 row)Mask Match.
 by rewrite(low_low _(Logic.eq_refl true:2<=32))Literal in Low.
Qed.
Lemma low_zext_keep n extra word:low n(zext extra word)=low n word.
Proof.
 change(low n(word++zeros extra)=low n word).
 elim:n word=>[word|n IH [|b tail]].
 - by rewrite !low0.
 - change(low n.+1(zeros extra)=zeros n.+1). by rewrite low_zeros.
 - change(low n.+1(b::(tail++zeros extra))=low n.+1(b::tail)). by rewrite !low_cons IH.
Qed.
Lemma extract_zero hi word:extract hi 0 word=low(hi+1)word.
Proof. by rewrite/extract/high size_low subn0 !subnn zeros0 drop0 cat0s. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem output_low_two{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 low 2(Store.acc 47213%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=low 2(Store.acc 51300%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[word[Eval Sink]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 47213%num DUTIBFAlignedAssume.DUTIBFAlignedAssume.output_body DUTIBFAlignedAssume.DUTIBFAlignedAssume.output_pending.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value DUTIBFAlignedAssume.DUTIBFAlignedAssume.output_body choices phase[::] _ _ _ (erefl true))in Eval.
 have Equal:=Some_inj Eval. rewrite -Equal in Sink.
 change(Store.acc 47213%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(TE.vtyp 47213%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(LoFirrtl.eunop_op(Upad 64)(TE.vtyp 51300%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(Store.acc 51300%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Sink.
 rewrite(NutProof.IBFOutputWordTypes.IBFOutputWordTypes.field_type view 47213%num(Fuint 64)ltac:(cbn[NutProof.IBFOutputWordTypes.IBFOutputWordTypes.fields List.In];tauto))(NutProof.IBFOutputWordTypes.IBFOutputWordTypes.field_type view 51300%num(Fuint 32)ltac:(cbn[NutProof.IBFOutputWordTypes.IBFOutputWordTypes.fields List.In];tauto))in Sink.
 have[SourceType[source[SourceValue SourceSink]]]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,5)51300%num(@Eref VarOrder.T 51528%num)(erefl _)(erefl true).
 have Width:size(Store.acc 51300%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 32.
 { by rewrite SourceSink -SourceType(NutProof.IBFOutputWordTypes.IBFOutputWordTypes.field_type view 51300%num(Fuint 32)ltac:(cbn[NutProof.IBFOutputWordTypes.IBFOutputWordTypes.fields List.In];tauto))NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 cbn[LoFirrtl.eunop_op]in Sink. rewrite Width in Sink.
 change(Store.acc 47213%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(zext 32(Store.acc 51300%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Sink.
 by rewrite Sink NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(Logic.eq_refl true:2<=64))low_zext_keep.
Qed.
Theorem captured_word choices initial whole id source:
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id source ->
 DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id source ->
 extract 1 0(Store.acc 51300%num source)=[::true;true].
Proof.
 move=>Domain Reach Capture. have IM:=NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.captured_im choices initial whole id source Domain Reach Capture.
 have Low:=im_word_low_two _ IM.
 destruct Capture as[older[inputs[states[entry[view[History[Same Conditions]]]]]]].
 rewrite Same in Low. rewrite(output_low_two view)in Low.
 rewrite Same extract_zero. exact Low.
Qed.
Print Assumptions captured_word.
End IBFCapturedIMWord.
