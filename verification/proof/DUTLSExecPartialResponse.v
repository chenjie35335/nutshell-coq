From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTLSExecPartialCompletion DUTLSExecPartialResponseBindings DUTLSUInnerStateTransition DUTLSUInnerStateCases DUTLSUResponseRoute ParameterizedRFTransitionCone.
Module DUTLSExecPartialResponse.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma response_one :is_zero(Store.acc 44946%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 44946%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Active.
 have Fitted:=DUTLSUResponseRoute.DUTLSUResponseRoute.alias_44946 view.
 have Width:size(Store.acc 44946%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1.
 { by rewrite Fitted ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 destruct(Store.acc 44946%num(ActualRegisterLane.ActualRegisterLane.lane_store view))as[|bit rest];first discriminate Width.
 destruct rest;last discriminate Width. destruct bit;first reflexivity. discriminate Active.
Qed.
Theorem partial_response_next :Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 is_zero(Store.acc 44946%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 2 3 else from_nat 2 0.
Proof.
 move=> Word Partial Response.
 have Ready:=DUTLSUResponseRoute.DUTLSUResponseRoute.inner_ready view.
 have Present:=response_one Response.
 have TR:TE.vtyp 44975%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSExecPartialResponseBindings.DUTLSExecPartialResponseBindings.wire_type. cbn[DUTLSExecPartialResponseBindings.DUTLSExecPartialResponseBindings.wires List.In];tauto. }
 have TV:TE.vtyp 44946%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSExecPartialResponseBindings.DUTLSExecPartialResponseBindings.wire_type. cbn[DUTLSExecPartialResponseBindings.DUTLSExecPartialResponseBindings.wires List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45506%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 44975%num)(@Eref VarOrder.T 44946%num))(DUTLSExecPartialResponseBindings.DUTLSExecPartialResponseBindings.statement_by_index 0 erefl).
 have [_ Fire]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node erefl.
 rewrite value_binary in Fire. cbn[LoFirrtl.type_of_fexpr]in Fire.
 rewrite TR TV !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Ready Present in Fire.
 have One:Store.acc 45506%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by exact Fire.
 have Width:size(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite Word size_from_nat.
 have Next:=DUTLSUInnerStateTransition.DUTLSUInnerStateTransition.next_state view Width.
 have Case:=DUTLSUInnerStateCases.DUTLSUInnerStateCases.mode_2 view Word.
 rewrite Case One Partial in Next. exact Next.
Qed.
Theorem partial_slot_next_idle :Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 3 ->
 Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 0.
Proof.
 move=> Word.
 have Width:size(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite Word size_from_nat.
 have Next:=DUTLSUInnerStateTransition.DUTLSUInnerStateTransition.next_state view Width.
 have Case:=DUTLSUInnerStateCases.DUTLSUInnerStateCases.mode_3 view Word.
 rewrite Case in Next. destruct(is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Next.
Qed.
End Actual.
Print Assumptions partial_response_next.
Print Assumptions partial_slot_next_idle.
End DUTLSExecPartialResponse.
