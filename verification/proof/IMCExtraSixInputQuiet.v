From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCFetchNextInputSpan IBFExtraSixInvalidHold FetchResetAliases FetchRedirectCancellation IMCCaptureControlFacts DUTIBFControlFields MscratchWriteOwnerSignal.
Module IMCExtraSixInputQuiet.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma controls {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store view)=false ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\is_zero(Store.acc 46571%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>NoInput Clear. have[CacheReset Redirect]:=IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel_false _ Clear.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46570%num 46569%num 1
 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)
 ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have Width:size(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[b Word]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.width_one_bit _ Width.
 have Input:Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { rewrite Word in NoInput. destruct b;[discriminate NoInput|exact Word]. }
 have[_[_ Mask]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes view.
 rewrite Redirect in Mask.
 have Reset1343:is_zero(Store.acc 1343%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite(FetchResetAliases.FetchResetAliases.shared_reset view)-(FetchResetAliases.FetchResetAliases.cache_reset_equal view).
 have ResetIBF:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view 46571%num 1343%num ltac:(apply IMCCaptureControlFacts.IMCCaptureControlFacts.reset_pending;cbn[IMCCaptureControlFacts.IMCCaptureControlFacts.reset_statements List.In];tauto)Reset1343.
 exact(conj Input(conj Mask ResetIBF)).
Qed.
Theorem actual_cursor_hold choices initial whole first current:
 IMCFetchNextInputSpan.IMCFetchNextInputSpan.quiet choices initial whole first current ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices first))=from_nat 2 1 ->
 Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices first))=from_nat 3 6 ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 2 1 /\
 Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 3 6.
Proof.
 move=>Path. induction Path as[current|first before after records Path IH Run Link Eval NoInput Clear];move=>State Offset.
 - exact(conj State Offset).
 - have[State0 Offset0]:=IH State Offset.
   have[Input[Mask ResetIBF]]:=controls(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)NoInput Clear.
   destruct Link as[k older i0 s0 i1 s1 tok stores captured labels cache query output v0 v1 Actual Prefix Trace].
   exact(IBFExtraSixInvalidHold.IBFExtraSixInvalidHold.actual_two_views choices _ _ _ _ _ _ _ v0 v1 State0 Offset0 Input Mask ResetIBF).
Qed.
End IMCExtraSixInputQuiet.
