From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require TLBRegisterProjection ActualFlatEdgeView ActualRegisterLane LoRFRegisterFacts ParameterizedRFTransitionCone MscratchWriteOwnerZero.
Module MDUResetRegisterZero.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Theorem zero_reset_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 identifier width clk reset source dp ds cp cs:
 lo_module_0_stmts=dp++@Sreg VarOrder.T(LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register identifier width clk)::ds ->
 lo_module_0_stmts=cp++@Sfcnct VarOrder.T identifier(@Emux VarOrder.T(@Eref VarOrder.T reset)(@Econst VarOrder.T(Fuint width)(zeros width))(@Eref VarOrder.T source))::cs ->
 identifier \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts ->
 all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier)dp=true ->
 all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside identifier)ds=true ->
 all(TLBRegisterProjection.register_outside identifier)cs=true ->
 is_zero(Store.acc reset(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc identifier(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros width.
Proof.
 move=>Decl Drive Member Before After Tail Reset.
 have[word[Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view identifier width clk dp ds cp cs
 (@Emux VarOrder.T(@Eref VarOrder.T reset)(@Econst VarOrder.T(Fuint width)(zeros width))(@Eref VarOrder.T source))Decl Drive Member Before After Tail.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value (@Emux VarOrder.T(@Eref VarOrder.T reset)(@Econst VarOrder.T(Fuint width)(zeros width))(@Eref VarOrder.T source)) choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody identifier)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Logic.eq_refl)in Value.
 have Same:=Some_inj Value. rewrite -Same in Next.
 have Zero:is_zero(LoCircuit.LoCircuit.value(@Emux VarOrder.T(@Eref VarOrder.T reset)(@Econst VarOrder.T(Fuint width)(zeros width))(@Eref VarOrder.T source))(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))=true.
 { rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux.
   cbn[LoFirrtl.type_of_fexpr]. rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Reset.
   destruct(TE.vtyp source(ActualFlatEdgeView.ActualFlatEdgeView.view_types view));cbn;try reflexivity.
   apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext. exact(zeros_is_zero width). }
 have ZFit:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit(Fuint width)_ Zero.
 have Width:size(LoCircuit.LoCircuit.fit(Fuint width)(LoCircuit.LoCircuit.value(@Emux VarOrder.T(@Eref VarOrder.T reset)(@Econst VarOrder.T(Fuint width)(zeros width))(@Eref VarOrder.T source))(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)))=width.
 { by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 have Equal:=is_zero_zeros ZFit. rewrite Width in Equal. exact(Logic.eq_trans Next Equal).
Qed.
Print Assumptions zero_reset_next.
End MDUResetRegisterZero.
