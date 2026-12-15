From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require MscratchReadWriteAddressSignal MscratchWritePrivilegeBindings MscratchDataTypes MscratchWriteOwnerSignal MscratchWriteOwnerBindings MscratchWriteOwnerZero MscratchWriteHold.
Module CSRSoftwareWriteBaseZero.





Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
(* This is a local consequence of the actual default-function branch, not a
   proposed caller/environment restriction for the original assertion. *)
Lemma default_function_disables_base {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41539%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0 ->
 is_zero(Store.acc 43804%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Function.
 have N:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44045%num (@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 41539%num)(@Econst VarOrder.T(Fuint 1)[::false])) ltac:(apply NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.pending;cbn[NutProof.MscratchWritePrivilegeBindings.MscratchWritePrivilegeBindings.statements List.In];tauto).
 have[TypeRight Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 44045%num _ N(erefl true).
 rewrite LoExpressionFacts.value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(MscratchDataTypes.MscratchDataTypes.wire_type view 41539%num(Fuint 7)(or_introl(erefl _)))Function in Value.
 have Clear:is_zero(Store.acc 44045%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Value;reflexivity.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44042%num (@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 41543%num)(@Eref VarOrder.T 44045%num)) ltac:(apply MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.pending;cbn[MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.statements List.In];tauto).
 have[_ Band]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 44042%num _ Node(erefl true).
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Band.
 cbn[LoFirrtl.type_of_fexpr]in TypeRight,Band.
 rewrite(MscratchReadWriteAddressSignal.MscratchReadWriteAddressSignal.wire_type view) TypeRight in Band.
 have Z42:is_zero(Store.acc 44042%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite Band. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right _ _ _ _ Clear). }
 have Z40:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 44040%num 44042%num 44041%num ltac:(apply MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.pending;cbn[MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.statements List.In];tauto)Z42.
 have Z314:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43314%num 44040%num 44039%num ltac:(apply MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.pending;cbn[MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.statements List.In];tauto)Z40.
 have Z804:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43804%num 43314%num 44026%num ltac:(apply MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.pending;cbn[MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.statements List.In];tauto)Z314.
 exact Z804.
Qed.
Lemma inactive_csr_port_disables_base {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 41543%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 43804%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Inactive.
 have Z42:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 44042%num 41543%num 44045%num ltac:(apply MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.pending;cbn[MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.statements List.In];tauto)Inactive.
 have Z40:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 44040%num 44042%num 44041%num ltac:(apply MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.pending;cbn[MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.statements List.In];tauto)Z42.
 have Z314:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43314%num 44040%num 44039%num ltac:(apply MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.pending;cbn[MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.statements List.In];tauto)Z40.
 exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43804%num 43314%num 44026%num ltac:(apply MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.pending;cbn[MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.statements List.In];tauto)Z314).
Qed.
Theorem actual_nonwrite_path {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 (is_zero(Store.acc 41543%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true \/Store.acc 41539%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0) ->
 is_zero(Store.acc 43804%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof. move=>[Idle|Function];[exact(inactive_csr_port_disables_base view Idle)|exact(default_function_disables_base view Function)]. Qed.
End CSRSoftwareWriteBaseZero.
Print Assumptions CSRSoftwareWriteBaseZero.actual_nonwrite_path.
