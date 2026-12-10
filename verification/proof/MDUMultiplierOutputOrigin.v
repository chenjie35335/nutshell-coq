From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MDUMultiplierOutputOriginBindings MDUMultiplierPipelineAlignment MDURequestControl MDULaunchOwner MDUInputPorts MscratchWriteOwnerSignal MscratchWriteOwnerZero MscratchWriteFuCode NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ParameterizedRFTransitionCone LoExpressionFacts.
Module MDUMultiplierOutputOrigin.
Definition fields:seq(VarOrder.T*fgtyp):=[::(44422%num,Fuint 1);(44402%num,Fuint 1)].
Definition checked_types:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun field=>TE.find field.1 table==Some field.2)fields|None=>false end.
Lemma types_certificate:checked_types=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma field_type {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)fields ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=types_certificate. unfold checked_types in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env.
Ltac member:=apply MDUMultiplierOutputOriginBindings.MDUMultiplierOutputOriginBindings.pending;cbn[MDUMultiplierOutputOriginBindings.MDUMultiplierOutputOriginBindings.statements List.In];tauto.
Lemma accepted_input_active {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 44894%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Accepted.
 have A02:is_zero(Store.acc 44402%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { case Zero:(is_zero(Store.acc 44402%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
   have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 44894%num _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44894%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 44422%num)(@Eref VarOrder.T 44402%num))ltac:(member))Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
   cbn[LoFirrtl.type_of_fexpr]in Value.
   rewrite(field_type view 44422%num(Fuint 1)ltac:(cbn[fields List.In];tauto))(field_type view 44402%num(Fuint 1)ltac:(cbn[fields List.In];tauto))in Value.
   have Bad:is_zero(Store.acc 44894%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
   { rewrite Value. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right 1 1 _ _ Zero). }
   by rewrite Bad in Accepted. }
 have A01:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view 44402%num 44401%num ltac:(member))A02.
 exact(MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 44401%num 41551%num 44443%num ltac:(member))A01).
Qed.
Theorem output_origin choices cycle p1 p2 p3 p4 older i0 s0 i1 s1 i2 s2 i3 s3 i4 s4 tokens stores
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2)
 (v3:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p3 s2 i3 s3)
 (v4:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p4 s3 i4 s4):
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle s0 tokens stores ->
 is_zero(Store.acc 44412%num(ActualRegisterLane.ActualRegisterLane.lane_store v4))=false ->
 exists owner issue ex1 wb1 ex2 wb2,
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner /\
 stores owner=Some issue /\
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits issue ex1 wb1 ex2 wb2 /\
 is_zero(Store.acc 44894%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false /\
 Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand false ex1 wb1 issue) /\
 Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true ex2 wb2 issue).
Proof.
 move=>History Active.
 have[Aligned _]:=MDUMultiplierPipelineAlignment.MDUMultiplierPipelineAlignment.four_edge_alignment choices _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v0 v1 v2 v3 v4.
 rewrite(MDURequestControl.MDURequestControl.multiplier_valid_output v4)Aligned ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Active.
 have Accepted:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit(Fuint 1)(Store.acc 44894%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)))Active.
 have[owner[Slot FU]]:=MDULaunchOwner.MDULaunchOwner.actual_request_owner choices cycle s0 tokens stores older i0 v0 History(accepted_input_active v0 Accepted).
 have[issue[ex1[wb1[ex2[wb2[At[Flags[Left Right]]]]]]]]:=MDUInputPorts.MDUInputPorts.same_owner_operands choices cycle s0 tokens stores History older i0 v0 owner Slot.
 exists owner,issue,ex1,wb1,ex2,wb2. exact(conj Slot(conj At(conj Flags(conj Accepted(conj Left Right))))).
Qed.
Print Assumptions accepted_input_active.
Print Assumptions output_origin.
End MDUMultiplierOutputOrigin.
