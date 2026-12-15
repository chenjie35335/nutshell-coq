From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require FrontendDecoderOwnerWordSource IBFCapturedIMWord IMCPCExpectedCursorLedger.
Module IMCPCReceiptCaptureWord.









Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem output_word{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 low 32(Store.acc 47213%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=low 32(Store.acc 51300%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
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
 by rewrite Sink NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(Logic.eq_refl true:32<=64))IBFCapturedIMWord.IBFCapturedIMWord.low_zext_keep.
Qed.
Theorem receipt_capture_word choices initial whole current entry last origins items sources owners owner receipt id capture:
 NutProof.FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners ->
 NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices current owner=Some receipt ->owners owner=Some(id,capture) ->
 low 32(NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_code receipt)=low 32(Store.acc 51300%num capture).
Proof.
 move=>Flow Receipt Source.
 have[issue[At[Owner[Cycle[Code[PC Target]]]]]]:=NutProof.IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.receipt_from_owner choices current owner receipt Receipt.
 have[wordid[wordstore[WordSource Value]]]:=NutProof.FrontendDecoderOwnerWordSource.FrontendDecoderOwnerWordSource.owner_word _ _ _ _ _ _ _ _ _ _ Flow owner issue At.
 rewrite Source in WordSource. inversion WordSource;subst wordid wordstore.
 have[cfid[cfstore[CFSource[Capture Rest]]]]:=NutProof.FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.owner_source _ _ _ _ _ _ _ _ _ _ Flow owner issue At.
 rewrite Source in CFSource. inversion CFSource;subst cfid cfstore.
 rewrite Code Value NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(erefl true:32<=64)).
 destruct Capture as[older[inputs[states[oldentry[view[History[Same Conditions]]]]]]].
 rewrite Same. exact(output_word view).
Qed.
End IMCPCReceiptCaptureWord.
Print Assumptions IMCPCReceiptCaptureWord.receipt_capture_word.
