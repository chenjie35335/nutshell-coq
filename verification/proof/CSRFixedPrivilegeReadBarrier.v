From NutProof Require ReferenceAddPathTypeMembers.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CSRSretSelectionGates CSRMscratchLowPrivilegeReadEffects CSRMscratchLocalIllegalBindings.
Module CSRFixedPrivilegeReadBarrier.
Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
(* The apparent configuration-bypass branch is absent from the actual circuit:
   port41494 is tied low, so local illegal-access checking is always enabled. *)
Theorem fixed_configuration {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41494%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 43312%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 have Typ:=CSRSretSelectionGates.CSRSretSelectionGates.field_type view 41494%num(Fuint 1)
 ltac:(cbn[CSRSretSelectionBindings.CSRSretSelectionBindings.fields List.In];tauto).
 have[word[Value Conn]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41494%num _
 ltac:(apply CSRSretSelectionBindings.CSRSretSelectionBindings.pending;exact (ReferenceAddPathTypeMembers.type_source_nth_member (@Sskip VarOrder.T) CSRSretSelectionBindings.CSRSretSelectionBindings.statements 1 Logic.eq_refl)).
 change(Some[::false]=Some word)in Value.
 have Word:=Some_inj Value. rewrite -Word in Conn.
 change(Store.acc 41494%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(TE.vtyp 41494%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))[::false])in Conn.
 rewrite Typ in Conn.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43312%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 41494%num)(@Econst VarOrder.T(Fuint 1)[::false]))
 ltac:(apply CSRMscratchLocalIllegalBindings.CSRMscratchLocalIllegalBindings.config_pending;cbn[CSRMscratchLocalIllegalBindings.CSRMscratchLocalIllegalBindings.config_node List.In];tauto).
 have[_ Compare]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 43312%num _ Node(erefl true).
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Compare.
 cbn[LoFirrtl.type_of_fexpr]in Compare. rewrite Typ Conn in Compare.
 split;first exact Conn. exact Compare.
Qed.
Theorem low_mode_illegal_equals_access {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)priv:
 List.In priv[::0;1;2] ->
 Store.acc 43683%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 12 832 ->
 Store.acc 41960%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 priv ->
 Store.acc 43310%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 [::~~is_zero(Store.acc 43314%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 move=>Class Address Mode.
 have[_ Illegal]:=CSRMscratchLowPrivilegeReadEffects.CSRMscratchLowPrivilegeReadEffects.low_mode_local_illegal view priv Class Address Mode.
 have[_ Config]:=fixed_configuration view.
 by rewrite Illegal Config /= andbT.
Qed.
Theorem low_mode_active_access_illegal {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)priv:
 List.In priv[::0;1;2] ->
 Store.acc 43683%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 12 832 ->
 Store.acc 41960%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 priv ->
 is_zero(Store.acc 43314%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 43310%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Class Address Mode Active.
 by rewrite(low_mode_illegal_equals_access view priv Class Address Mode)Active.
Qed.
Theorem config_clear_unreachable {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 43312%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof. have[_ Config]:=fixed_configuration view. by rewrite Config. Qed.
End CSRFixedPrivilegeReadBarrier.
