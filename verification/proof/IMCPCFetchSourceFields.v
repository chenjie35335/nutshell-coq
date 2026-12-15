From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane LoadSynchronizedReceiptExecution FetchResetAliases FetchRedirectCancellation DUTIBFControlFields DUTFrontendPipelineBits MscratchWriteOwnerSignal IMCCaptureControlFacts.
Module IMCPCFetchSourceFields.
Definition cancel(store:Store.t):bool:= ~~is_zero(Store.acc 157%num store)|| ~~is_zero(Store.acc 46584%num store).
Lemma cancel_false store:cancel store=false ->is_zero(Store.acc 157%num store)=true /\is_zero(Store.acc 46584%num store)=true.
Proof. unfold cancel. case:(is_zero(Store.acc 157%num store));case:(is_zero(Store.acc 46584%num store));cbn;move=>Clear;try discriminate Clear;split;reflexivity. Qed.
Definition crossing_pc choices(before:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):bits:=LoCircuit.LoCircuit.fit(Fuint 39)
 (cat(from_nat 3 6)(extract 38 3(Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))))).
Lemma hot_controls{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->cancel(ActualRegisterLane.ActualRegisterLane.lane_store view)=false ->
 Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 is_zero(Store.acc 1343%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\is_zero(Store.acc 46571%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Input Clear. have[CacheReset Redirect]:=cancel_false _ Clear.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46570%num 46569%num 1
 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)
 ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have Width:size(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[b Word]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.width_one_bit _ Width.
 have InputWord:Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { rewrite Word in Input. destruct b;[exact Word|discriminate Input]. }
 have[_[_ Mask]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes view. rewrite Redirect in Mask.
 have Reset1343:is_zero(Store.acc 1343%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite(FetchResetAliases.FetchResetAliases.shared_reset view)-(FetchResetAliases.FetchResetAliases.cache_reset_equal view).
 have ResetIBF:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view 46571%num 1343%num ltac:(apply IMCCaptureControlFacts.IMCCaptureControlFacts.reset_pending;cbn[IMCCaptureControlFacts.IMCCaptureControlFacts.reset_statements List.In];tauto)Reset1343.
 exact(conj InputWord(conj Mask(conj Reset1343 ResetIBF))).
Qed.
Lemma clear_cancel choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):
 is_zero(Store.acc 1343%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 is_zero(Store.acc 47254%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=false.
Proof.
 move=>Rst Flush.
 have Cache:is_zero(Store.acc 157%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true.
 { rewrite(FetchResetAliases.FetchResetAliases.cache_reset_equal(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))-(FetchResetAliases.FetchResetAliases.shared_reset(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)). exact Rst. }
 have[_[Front _]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current).
 rewrite Front in Flush. unfold cancel. rewrite Cache /=.
 case Test:(is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))));first reflexivity.
 rewrite Test in Flush. discriminate Flush.
Qed.
End IMCPCFetchSourceFields.
