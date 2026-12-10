From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MDURequestControl MDULaunchOwnerBindings MscratchWriteOwnerSignal MscratchWriteOwnerZero MscratchWriteFuCode DUTIssueControlContract ParameterizedRFTransitionCone LoExpressionFacts EXFunctionHistory EXFunctionHistoryRaw EXTokenHistoryValidity EXWBCheckerTokenStep.
Module MDULaunchOwner.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env.
Ltac member:=apply MDULaunchOwnerBindings.MDULaunchOwnerBindings.pending;cbn[MDULaunchOwnerBindings.MDULaunchOwnerBindings.statements List.In];tauto.
Lemma code2 word:size word=3 ->
 is_zero(LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.ebinop_op(Bcomp Beq)(Fuint 3)(Fuint 2)word[::false;true]))=false ->word=from_nat 3 2.
Proof.
 destruct word as[|a[|b[|c[|d rest]]]];cbn[size];move=>Width;try discriminate.
 destruct a,b,c;vm_compute;move=>Active;try discriminate;reflexivity.
Qed.
Theorem active_input_live_fu {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2 /\
 is_zero(Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Active.
 have A50:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view 41551%num 41550%num ltac:(member))Active.
 have A05:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_ref_zero view 41550%num 41705%num ltac:(member))A50.
 have A16:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 41705%num 41816%num 41815%num ltac:(member))A05.
 have A17:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 41816%num 41817%num 8009%num ltac:(member))A16.
 have TFU:=MDURequestControl.MDURequestControl.field_type view 7967%num(Fuint 3)ltac:(cbn[MDURequestControl.MDURequestControl.fields List.In];tauto).
 have TLive:=MDURequestControl.MDURequestControl.field_type view 8009%num(Fuint 1)ltac:(cbn[MDURequestControl.MDURequestControl.fields List.In];tauto).
 have[T17 E17]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 41817%num _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41817%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 7967%num)(@Econst VarOrder.T(Fuint 2)[::false;true]))ltac:(member))Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E17.
 cbn[LoFirrtl.type_of_fexpr]in E17,T17. rewrite TFU in E17.
 have Width:size(Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=3.
 { by rewrite DUTIssueControlContract.DUTIssueControlContract.observed_fu ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 split.
 - rewrite E17 in A17. exact(code2 _ Width A17).
 - case Z:(is_zero(Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
   have[_ E16]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 41816%num _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41816%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 41817%num)(@Eref VarOrder.T 8009%num))ltac:(member))Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E16.
   cbn[LoFirrtl.type_of_fexpr]in E16. rewrite T17 TLive in E16.
   have Zero:is_zero(Store.acc 41816%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { rewrite E16. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
     exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right 1 1 _ _ Z). }
   by rewrite Zero in A16.
Qed.
Theorem actual_request_owner choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists owner,EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner /\
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2.
Proof.
 move=>History Active. have[FU Live]:=active_input_live_fu view Active.
 have[Valid _]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens
 (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k states tokens stores History)_(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.active in Valid. rewrite Live in Valid.
 destruct(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens)as[owner|]eqn:Owner;last discriminate Valid.
 exists owner. by split.
Qed.
Print Assumptions active_input_live_fu.
Print Assumptions actual_request_owner.
End MDULaunchOwner.
