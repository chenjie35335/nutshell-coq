From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require FrontendDecoderOwnerWordSource IBFCapturedIMWord IMPCReceiptCheckerFields IMPCExpectedNonBRUStep IMPCJointInvariantDraft.
Module IMPCReceiptCaptureSuccessor.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module Word:=FrontendDecoderOwnerWordSource.FrontendDecoderOwnerWordSource.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=LoCircuit.LoCircuit.
Module B:=IBFOutputWordTypes.IBFOutputWordTypes.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Theorem output_opcode{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 low 7(Store.acc 47213%num(A.lane_store view))=low 7(Store.acc 51300%num(A.lane_store view)).
Proof.
 have[word[Eval Sink]]:=V.view_connections view 47213%num DUTIBFAlignedAssume.DUTIBFAlignedAssume.output_body DUTIBFAlignedAssume.DUTIBFAlignedAssume.output_pending.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value DUTIBFAlignedAssume.DUTIBFAlignedAssume.output_body choices phase[::] _ _ _ (erefl true))in Eval.
 have Equal:=Some_inj Eval. rewrite -Equal in Sink.
 change(Store.acc 47213%num(A.lane_store view)=C.fit(TE.vtyp 47213%num(V.view_types view))(LoFirrtl.eunop_op(Upad 64)(TE.vtyp 51300%num(V.view_types view))(Store.acc 51300%num(A.lane_store view))))in Sink.
 rewrite(B.field_type view 47213%num(Fuint 64)ltac:(cbn[B.fields List.In];tauto))(B.field_type view 51300%num(Fuint 32)ltac:(cbn[B.fields List.In];tauto))in Sink.
 have[SourceType[source[SourceValue SourceSink]]]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,5)51300%num(@Eref VarOrder.T 51528%num)(erefl _)(erefl true).
 have Width:size(Store.acc 51300%num(A.lane_store view))= 32.
 { by rewrite SourceSink -SourceType(B.field_type view 51300%num(Fuint 32)ltac:(cbn[B.fields List.In];tauto))Fit.fit_uint_low size_low. }
 cbn[LoFirrtl.eunop_op]in Sink. rewrite Width in Sink.
 change(Store.acc 47213%num(A.lane_store view)=C.fit(Fuint 64)(zext 32(Store.acc 51300%num(A.lane_store view))))in Sink.
 by rewrite Sink Fit.fit_uint_low(low_low _(Logic.eq_refl true:7<=64))IBFCapturedIMWord.IBFCapturedIMWord.low_zext_keep.
Qed.
Theorem receipt_capture_opcode choices initial whole current entry last origins items sources owners owner receipt id capture:
 G.flow choices initial whole current entry last origins items sources owners ->
 E.actual_receipt choices current owner=Some receipt ->owners owner=Some(id,capture) ->
 low 7(E.retired_code receipt)=low 7(Store.acc 51300%num capture).
Proof.
 move=>Flow Receipt Source.
 have[issue[At[Owner[Cycle[Code[PC Target]]]]]]:=E.receipt_from_owner choices current owner receipt Receipt.
 have[wordid[wordstore[WordSource Value]]]:=Word.owner_word _ _ _ _ _ _ _ _ _ _ Flow owner issue At.
 rewrite Source in WordSource. inversion WordSource;subst wordid wordstore.
 have[cfid[cfstore[CFSource[Capture Rest]]]]:=G.owner_source _ _ _ _ _ _ _ _ _ _ Flow owner issue At.
 rewrite Source in CFSource. inversion CFSource;subst cfid cfstore.
 rewrite Code Value Fit.fit_uint_low(low_low _(erefl true:7<=64)).
 destruct Capture as[older[inputs[states[oldentry[view[History[Same Conditions]]]]]]].
 rewrite Same. exact(output_opcode view).
Qed.
Theorem receipt_capture_nonbru choices initial whole current entry last origins items sources owners owner receipt c:
 G.flow choices initial whole current entry last origins items sources owners ->
 E.actual_receipt choices current owner=Some receipt ->owners owner=Some(J.capture_id c,J.capture_store c) ->
 low 39(Store.acc 7919%num(A.lane_store(P.actual choices current)))=J.cell_pc c ->
 E.is_bru(E.retired_code receipt)=false ->
 E.is_bru(Store.acc 51300%num(J.capture_store c))=false /\
 low 39(E.retired_successor receipt)=low 39(LoFirrtl.addB_ext(Store.acc 51299%num(J.capture_store c))(from_nat 3 4)).
Proof.
 move=>Flow Receipt Source PC NonBRU.
 have Opcode:=receipt_capture_opcode _ _ _ _ _ _ _ _ _ _ owner receipt _ _ Flow Receipt Source.
 split.
 - move:NonBRU. by rewrite/E.is_bru/E.is_branch/E.is_jal/E.is_jalr/E.opcode Opcode.
 - have[issue[At[Owner[Cycle[Code[ReceiptPC Target]]]]]]:=E.receipt_from_owner choices current owner receipt Receipt.
   have Kind:~~E.is_bru(E.retired_code receipt) by rewrite NonBRU.
   rewrite(IMPCReceiptCheckerFields.IMPCReceiptCheckerFields.successor_formula choices current owner receipt Receipt)
    (IMPCExpectedNonBRUStep.IMPCExpectedNonBRUStep.nonbru_successor _ _ _ Kind)(low_low _(leqnn 39))ReceiptPC PC.
   apply BranchPCRFJointResolvedStep.BranchPCRFJointResolvedStep.add_low39.
   by rewrite/J.cell_pc(low_low _(leqnn 39)).
Qed.
End IMPCReceiptCaptureSuccessor.
