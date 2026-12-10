From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require MscratchReadWriteAddressSignal MscratchWritePrivilegeBindings MscratchDataTypes MscratchWriteOwnerSignal MscratchWriteOwnerBindings MscratchWriteOwnerZero MscratchWriteHold MisaActualWriteBindings CSRCapturedFunctionCause.
Module MisaActiveImmediateFunction.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Z:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Module B:=MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma default_function_disables_misa_write {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 Store.acc 41539%num(A.lane_store view)=from_nat 7 0 ->
 is_zero(Store.acc 43903%num(A.lane_store view))=true.
Proof.
 move=>Function.
 have N:=V.view_nodes view 44045%num (@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 41539%num)(@Econst VarOrder.T(Fuint 1)[::false])) ltac:(apply B.pending;cbn[B.statements List.In];tauto).
 have[TypeRight Value]:=P.node_legacy choices phase[::]_ _ 44045%num _ N(erefl true).
 rewrite LoExpressionFacts.value_binary P.value_ref P.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(MscratchDataTypes.MscratchDataTypes.wire_type view 41539%num(Fuint 7)(or_introl(erefl _)))Function in Value.
 have Clear:is_zero(Store.acc 44045%num(A.lane_store view))=true by rewrite Value;reflexivity.
 have Node:=V.view_nodes view 44042%num (@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 41543%num)(@Eref VarOrder.T 44045%num)) ltac:(apply MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.pending;cbn[MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.statements List.In];tauto).
 have[_ Band]:=P.node_legacy choices phase[::]_ _ 44042%num _ Node(erefl true).
 rewrite LoExpressionFacts.value_binary !P.value_ref in Band.
 cbn[LoFirrtl.type_of_fexpr]in TypeRight,Band.
 rewrite(MscratchReadWriteAddressSignal.MscratchReadWriteAddressSignal.wire_type view) TypeRight in Band.
 have Z42:is_zero(Store.acc 44042%num(A.lane_store view))=true.
 { rewrite Band. apply Z.zero_fit. exact(Z.zero_band_uint_right _ _ _ _ Clear). }
 have Z40:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 44040%num 44042%num 44041%num ltac:(apply MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.pending;cbn[MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.statements List.In];tauto)Z42.
 have Z314:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43314%num 44040%num 44039%num ltac:(apply MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.pending;cbn[MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.statements List.In];tauto)Z40.
 have Z804:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43804%num 43314%num 44026%num ltac:(apply MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.pending;cbn[MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.statements List.In];tauto)Z314.
 exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43903%num 43804%num 43908%num ltac:(apply MisaActualWriteBindings.MisaActualWriteBindings.pending;unfold MisaActualWriteBindings.MisaActualWriteBindings.statements;do 16 right;left;reflexivity)Z804).
Qed.
Theorem actual_active_csrrwi_function choices k states tokens stores previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern 5(Store.acc 7678%num(A.lane_store view)) ->
 is_zero(Store.acc 43903%num(A.lane_store view))=false ->Store.acc 41539%num(A.lane_store view)=from_nat 7 5.
Proof.
 move=>History Slot Pattern Active.
 have Class:List.In 5 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations by cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto.
 have[enqueue[source[Earlier[Capture[Raw[Function Cause]]]]]]:=CSRCapturedFunctionCause.CSRCapturedFunctionCause.same_owner_function_cause choices k states tokens stores previous inputs view owner 5 History Slot Class Pattern.
 case Clear:(is_zero(Store.acc 50659%num source))in Function;first exact Function.
 have Disabled:=default_function_disables_misa_write view Function.
 rewrite Disabled in Active. discriminate Active.
Qed.
Print Assumptions actual_active_csrrwi_function.
End MisaActiveImmediateFunction.
