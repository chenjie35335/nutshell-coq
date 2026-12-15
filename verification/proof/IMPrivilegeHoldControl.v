From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IMPrivilegeHoldBindings MscratchPrivilegeRegisterBindings ParameterizedRFTransitionCone.
Module IMPrivilegeHoldControl.







Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac member:=apply NutProof.IMPrivilegeHoldBindings.IMPrivilegeHoldBindings.pending;cbn[NutProof.IMPrivilegeHoldBindings.IMPrivilegeHoldBindings.statements List.In];tauto.
Ltac field:=apply NutProof.IMPrivilegeHoldBindings.IMPrivilegeHoldBindings.field_type;cbn[NutProof.IMPrivilegeHoldBindings.IMPrivilegeHoldBindings.fields List.In];tauto.
Lemma next_priority:
 Store.acc 41960%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 41544%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then low 2(Store.acc 41959%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))else from_nat 2 3.
Proof.
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view 41960%num 2 41545%num NutProof.MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_decl_prefix NutProof.MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_decl_suffix NutProof.MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_drive_prefix NutProof.MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_drive_suffix NutProof.MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_driver_body NutProof.MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_decl_split NutProof.MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_drive_split NutProof.MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_is_reg NutProof.MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_decl_before NutProof.MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_decl_after NutProof.MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_drive_after.
 rewrite(firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_driver_body choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody 41960%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Logic.eq_refl)in Value.
 have Word:=Some_inj Value. rewrite -Word in Next.
 unfold NutProof.MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.privilege_driver_body in Next. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Next.
 cbn[LoFirrtl.type_of_fexpr]in Next.
 rewrite(NutProof.IMPrivilegeHoldBindings.IMPrivilegeHoldBindings.field_type view 41959%num(Fuint 2)ltac:(cbn[NutProof.IMPrivilegeHoldBindings.IMPrivilegeHoldBindings.fields List.In];tauto))!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Next.
 change(Store.acc 41960%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(if ~~is_zero(Store.acc 41544%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then zext 0(zext 0(from_nat 2 3))else zext 0(Store.acc 41959%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Next.
 rewrite !zext0 in Next.
 case Reset:(is_zero(Store.acc 41544%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next|-*;rewrite Next;[exact(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low 2 _)|reflexivity].
Qed.
Theorem actual_reset:
 is_zero(Store.acc 41544%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 41960%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 3.
Proof. move=>Reset. by rewrite next_priority Reset. Qed.
Theorem actual_hold:
 is_zero(Store.acc 41544%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 42680%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 42818%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 42916%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 43018%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 41960%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=low 2(Store.acc 41960%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Reset Trap Mret Sret Uret.
 have[_ U]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42919%num(@Emux VarOrder.T(@Eref VarOrder.T 43018%num)(@Eref VarOrder.T 43021%num)(@Eref VarOrder.T 41960%num))ltac:(member))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux Uret !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in U. cbn[LoFirrtl.type_of_fexpr]in U.
 rewrite(NutProof.IMPrivilegeHoldBindings.IMPrivilegeHoldBindings.field_type view 43021%num(Fuint 2)ltac:(cbn[NutProof.IMPrivilegeHoldBindings.IMPrivilegeHoldBindings.fields List.In];tauto))(NutProof.IMPrivilegeHoldBindings.IMPrivilegeHoldBindings.field_type view 41960%num(Fuint 2)ltac:(cbn[NutProof.IMPrivilegeHoldBindings.IMPrivilegeHoldBindings.fields List.In];tauto))in U.
 change(Store.acc 42919%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(zext 0(Store.acc 41960%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in U. rewrite zext0 in U.
 have[_ S]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42819%num(@Emux VarOrder.T(@Eref VarOrder.T 42916%num)(@Eref VarOrder.T 42920%num)(@Eref VarOrder.T 42919%num))ltac:(member))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux Sret !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in S. cbn[LoFirrtl.type_of_fexpr]in S.
 rewrite(NutProof.IMPrivilegeHoldBindings.IMPrivilegeHoldBindings.field_type view 42920%num(Fuint 2)ltac:(cbn[NutProof.IMPrivilegeHoldBindings.IMPrivilegeHoldBindings.fields List.In];tauto))(NutProof.IMPrivilegeHoldBindings.IMPrivilegeHoldBindings.field_type view 42919%num(Fuint 2)ltac:(cbn[NutProof.IMPrivilegeHoldBindings.IMPrivilegeHoldBindings.fields List.In];tauto))in S.
 change(Store.acc 42819%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(zext 0(Store.acc 42919%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in S. rewrite zext0 in S.
 have[_ M]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42689%num(@Emux VarOrder.T(@Eref VarOrder.T 42818%num)(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 42819%num))ltac:(member))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux Mret !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in M. cbn[LoFirrtl.type_of_fexpr]in M.
 rewrite(NutProof.IMPrivilegeHoldBindings.IMPrivilegeHoldBindings.field_type view 42819%num(Fuint 2)ltac:(cbn[NutProof.IMPrivilegeHoldBindings.IMPrivilegeHoldBindings.fields List.In];tauto))in M.
 change(Store.acc 42689%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(zext 0(Store.acc 42819%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in M. rewrite zext0 in M.
 have[_ T]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41959%num(@Emux VarOrder.T(@Eref VarOrder.T 42680%num)(@Eref VarOrder.T 42690%num)(@Eref VarOrder.T 42689%num))ltac:(member))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux Trap !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in T. cbn[LoFirrtl.type_of_fexpr]in T.
 rewrite(NutProof.IMPrivilegeHoldBindings.IMPrivilegeHoldBindings.field_type view 42690%num(Fuint 2)ltac:(cbn[NutProof.IMPrivilegeHoldBindings.IMPrivilegeHoldBindings.fields List.In];tauto))(NutProof.IMPrivilegeHoldBindings.IMPrivilegeHoldBindings.field_type view 42689%num(Fuint 2)ltac:(cbn[NutProof.IMPrivilegeHoldBindings.IMPrivilegeHoldBindings.fields List.In];tauto))in T.
 change(Store.acc 41959%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(zext 0(Store.acc 42689%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in T. rewrite zext0 in T.
 by rewrite next_priority Reset T M S U !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(leqnn 2)).
Qed.
End Actual.
End IMPrivilegeHoldControl.
Print Assumptions IMPrivilegeHoldControl.actual_reset.
Print Assumptions IMPrivilegeHoldControl.actual_hold.
