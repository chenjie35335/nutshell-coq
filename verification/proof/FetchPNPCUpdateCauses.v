From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require FetchPNPCActualUpdateHistory FetchRequestHandshakeControl FetchSequentialPCBindings FrontendCFBranchIndexSourcePrefix MscratchWriteOwnerZero UIntBitwiseZero EffectiveWriteIntent ReferenceImmediateMuxSemantics.
Module FetchPNPCUpdateCauses.









Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac member:=apply FetchSequentialPCBindings.FetchSequentialPCBindings.control_equation_pending;cbn[FetchSequentialPCBindings.FetchSequentialPCBindings.control_equation_statements List.In];tauto.
Ltac field:=apply FetchSequentialPCBindings.FetchSequentialPCBindings.field_type;cbn[FetchSequentialPCBindings.FetchSequentialPCBindings.fields List.In];tauto.
Theorem actual_update_cause:
 is_zero(Store.acc 51626%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false \/
 (Store.acc 46593%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\Store.acc 46719%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]).
Proof.
 move=>Active. case Redirect:(is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last by left.
 right.
 have[a[b[c[d[e[f Controls]]]]]]:=FetchRequestHandshakeControl.FetchRequestHandshakeControl.actual_controls view.
 have Request:=proj1(proj2(proj2(proj2 Controls))).
 have Ready:=proj2(proj2(proj2(proj2 Controls))).
 have Both:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 51654%num 46593%num 46719%num(if e then a else c)b ltac:(member)ltac:(field)ltac:(field)Request Ready.
 have[_ OrValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51626%num _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51626%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 46584%num)(@Eref VarOrder.T 51654%num))ltac:(member))(erefl true).
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in OrValue. cbn[LoFirrtl.type_of_fexpr]in OrValue.
 have TL:TE.vtyp 46584%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 have TR:TE.vtyp 51654%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite TL TR Both in OrValue. cbn[LoFirrtl.ebinop_op]in OrValue. rewrite !zext0 in OrValue.
 change(Store.acc 51626%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(orB(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store view))[::(if e then a else c)&&b]))in OrValue.
 have Gate:(if e then a else c)&&b=true.
 { case Test:((if e then a else c)&&b);first reflexivity.
   have Zero:is_zero(Store.acc 51626%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { rewrite OrValue Test. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
     by rewrite UIntBitwiseZero.UIntBitwiseZero.or_zero_test Redirect. }
   rewrite Zero in Active. discriminate Active. }
 move/andP:Gate=>[ReqBit ReadyBit]. rewrite ReqBit in Request. rewrite ReadyBit in Ready. exact(conj Request Ready).
Qed.
End Actual.
Theorem actual_prefix_causes choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists last,FetchPNPCActualUpdateHistory.FetchPNPCActualUpdateHistory.history choices initial whole current last /\FetchPNPCActualUpdateHistory.FetchPNPCActualUpdateHistory.correspondence current last /\
 forall id request,last=Some(id,request) ->
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id request /\
 is_zero(Store.acc 46594%num request)=true /\
 (is_zero(Store.acc 46584%num request)=false \/
  (Store.acc 46593%num request=[::true] /\Store.acc 46719%num request=[::true])).
Proof.
 move=>Execution. have[last[History[Frontier Events]]]:=FetchPNPCActualUpdateHistory.FetchPNPCActualUpdateHistory.actual_prefix choices initial whole current records Execution.
 exists last. split;first exact History. split;first exact Frontier.
 move=>id request At. have[Reached[Reset Update]]:=Events id request At.
 have[prefix[future[previous[inputs[states[view[Whole[Length[Run Same]]]]]]]]]:=FrontendCFBranchIndexSourcePrefix.FrontendCFBranchIndexSourcePrefix.reached_view choices initial whole id request Reached.
 have Cause:=actual_update_cause view. rewrite -Same in Cause.
 exact(conj Reached(conj Reset(Cause Update))).
Qed.
Print Assumptions actual_prefix_causes.
End FetchPNPCUpdateCauses.
