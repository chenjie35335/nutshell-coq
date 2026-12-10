From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require FetchPNPCActualUpdateHistory FetchRequestHandshakeControl FetchSequentialPCBindings FrontendCFBranchIndexSourcePrefix MscratchWriteOwnerZero UIntBitwiseZero EffectiveWriteIntent ReferenceImmediateMuxSemantics.
Module FetchPNPCUpdateCauses.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module B:=FetchSequentialPCBindings.FetchSequentialPCBindings.
Module K:=FetchRequestHandshakeControl.FetchRequestHandshakeControl.
Module H:=FetchPNPCActualUpdateHistory.FetchPNPCActualUpdateHistory.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Ltac member:=apply B.control_equation_pending;cbn[B.control_equation_statements List.In];tauto.
Ltac field:=apply B.field_type;cbn[B.fields List.In];tauto.
Theorem actual_update_cause:
 is_zero(Store.acc 51626%num(A.lane_store view))=false ->
 is_zero(Store.acc 46584%num(A.lane_store view))=false \/
 (Store.acc 46593%num(A.lane_store view)=[::true] /\Store.acc 46719%num(A.lane_store view)=[::true]).
Proof.
 move=>Active. case Redirect:(is_zero(Store.acc 46584%num(A.lane_store view)));last by left.
 right.
 have[a[b[c[d[e[f Controls]]]]]]:=K.actual_controls view.
 have Request:=proj1(proj2(proj2(proj2 Controls))).
 have Ready:=proj2(proj2(proj2(proj2 Controls))).
 have Both:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 51654%num 46593%num 46719%num(if e then a else c)b ltac:(member)ltac:(field)ltac:(field)Request Ready.
 have[_ OrValue]:=P.node_legacy choices phase[::] _ _ 51626%num _
 (V.view_nodes view 51626%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 46584%num)(@Eref VarOrder.T 51654%num))ltac:(member))(erefl true).
 rewrite value_binary !P.value_ref in OrValue. cbn[LoFirrtl.type_of_fexpr]in OrValue.
 have TL:TE.vtyp 46584%num(V.view_types view)=Fuint 1 by field.
 have TR:TE.vtyp 51654%num(V.view_types view)=Fuint 1 by field.
 rewrite TL TR Both in OrValue. cbn[LoFirrtl.ebinop_op]in OrValue. rewrite !zext0 in OrValue.
 change(Store.acc 51626%num(A.lane_store view)=C.fit(Fuint 1)(orB(Store.acc 46584%num(A.lane_store view))[::(if e then a else c)&&b]))in OrValue.
 have Gate:(if e then a else c)&&b=true.
 { case Test:((if e then a else c)&&b);first reflexivity.
   have Zero:is_zero(Store.acc 51626%num(A.lane_store view))=true.
   { rewrite OrValue Test. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
     by rewrite UIntBitwiseZero.UIntBitwiseZero.or_zero_test Redirect. }
   rewrite Zero in Active. discriminate Active. }
 move/andP:Gate=>[ReqBit ReadyBit]. rewrite ReqBit in Request. rewrite ReadyBit in Ready. exact(conj Request Ready).
Qed.
End Actual.
Theorem actual_prefix_causes choices initial whole current records:
 S.execution choices initial whole current records ->
 exists last,H.history choices initial whole current last /\H.correspondence current last /\
 forall id request,last=Some(id,request) ->
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id request /\
 is_zero(Store.acc 46594%num request)=true /\
 (is_zero(Store.acc 46584%num request)=false \/
  (Store.acc 46593%num request=[::true] /\Store.acc 46719%num request=[::true])).
Proof.
 move=>Execution. have[last[History[Frontier Events]]]:=H.actual_prefix choices initial whole current records Execution.
 exists last. split;first exact History. split;first exact Frontier.
 move=>id request At. have[Reached[Reset Update]]:=Events id request At.
 have[prefix[future[previous[inputs[states[view[Whole[Length[Run Same]]]]]]]]]:=FrontendCFBranchIndexSourcePrefix.FrontendCFBranchIndexSourcePrefix.reached_view choices initial whole id request Reached.
 have Cause:=actual_update_cause view. rewrite -Same in Cause.
 exact(conj Reached(conj Reset(Cause Update))).
Qed.
Print Assumptions actual_prefix_causes.
End FetchPNPCUpdateCauses.
