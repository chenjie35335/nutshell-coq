From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryBackendCacheResponse DUTMemoryBackendCacheReady DUTLSUResponseRoute.
Module DUTMemoryBackendCacheConsumption.
Lemma fit_and_true word : LoCircuit.LoCircuit.fit(Fuint 1)(andB [::true]word)=LoCircuit.LoCircuit.fit(Fuint 1)word.
Proof.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 destruct word as[|bit rest];first reflexivity. by rewrite andB_cons !low_cons !low0.
Qed.
Theorem backend_response_consumed {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 3519%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Active.
 have Formula:=DUTMemoryBackendCacheResponse.DUTMemoryBackendCacheResponse.response_formula view.
 have Chosen:UIntComparisonZero.UIntComparisonZero.equal_unsigned [::false](Store.acc 7196%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { case Selected:(UIntComparisonZero.UIntComparisonZero.equal_unsigned [::false](Store.acc 7196%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   rewrite Formula Selected in Active. discriminate Active. }
 have Data:LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 211%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true].
 { rewrite Formula Chosen in Active.
   rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in Active |- *.
   destruct(Store.acc 211%num(ActualRegisterLane.ActualRegisterLane.lane_store view))as[|bit rest];first discriminate Active.
   rewrite low_cons low0 in Active |- *.
   destruct bit;first reflexivity. discriminate Active. }
 have Ready:=DUTMemoryBackendCacheReady.DUTMemoryBackendCacheReady.zero_selected_ready view Chosen(DUTLSUResponseRoute.DUTLSUResponseRoute.backend_ready view).
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3519%num (@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 46%num)(@Eref VarOrder.T 211%num))ltac:(apply DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.control_equation_pending;cbn[DUTMemoryBackendCacheResponseBindings.DUTMemoryBackendCacheResponseBindings.control_equation_statements List.In];tauto).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ Node Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(DUTMemoryBackendCacheReady.DUTMemoryBackendCacheReady.type_46 view)(DUTMemoryBackendCacheResponse.DUTMemoryBackendCacheResponse.type_211 view) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Ready in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 change(Store.acc 3519%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(andB [::true](Store.acc 211%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 by rewrite fit_and_true Data in Value.
Qed.
Print Assumptions backend_response_consumed.
End DUTMemoryBackendCacheConsumption.
