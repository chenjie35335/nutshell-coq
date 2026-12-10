From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IMPrivilegeHoldBindings MscratchPrivilegeRegisterBindings ParameterizedRFTransitionCone.
Module IMPrivilegeHoldControl.
Module B:=IMPrivilegeHoldBindings.IMPrivilegeHoldBindings.
Module Reg:=MscratchPrivilegeRegisterBindings.MscratchPrivilegeRegisterBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module F:=LoFormalExpr.LoFormalExpr.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Ltac field:=apply B.field_type;cbn[B.fields List.In];tauto.
Lemma next_priority:
 Store.acc 41960%num(C.next_registers(V.view_state view))=
 if is_zero(Store.acc 41544%num(A.lane_store view))then low 2(Store.acc 41959%num(A.lane_store view))else from_nat 2 3.
Proof.
 have[word[Value Next]]:=A.lane_driver_value view 41960%num 2 41545%num Reg.privilege_decl_prefix Reg.privilege_decl_suffix Reg.privilege_drive_prefix Reg.privilege_drive_suffix Reg.privilege_driver_body Reg.privilege_decl_split Reg.privilege_drive_split Reg.privilege_is_reg Reg.privilege_decl_before Reg.privilege_decl_after Reg.privilege_drive_after.
 rewrite(F.invalid_free_value Reg.privilege_driver_body choices phase[::](F.ConnectionBody 41960%num)(A.lane_store view)(V.view_types view)Logic.eq_refl)in Value.
 have Word:=Some_inj Value. rewrite -Word in Next.
 unfold Reg.privilege_driver_body in Next. rewrite P.value_mux in Next.
 cbn[LoFirrtl.type_of_fexpr]in Next.
 rewrite(B.field_type view 41959%num(Fuint 2)ltac:(cbn[B.fields List.In];tauto))!P.value_ref P.value_literal in Next.
 change(Store.acc 41960%num(C.next_registers(V.view_state view))=C.fit(Fuint 2)(if ~~is_zero(Store.acc 41544%num(A.lane_store view))then zext 0(zext 0(from_nat 2 3))else zext 0(Store.acc 41959%num(A.lane_store view))))in Next.
 rewrite !zext0 in Next.
 case Reset:(is_zero(Store.acc 41544%num(A.lane_store view)))in Next|-*;rewrite Next;[exact(P.fit_uint_low 2 _)|reflexivity].
Qed.
Theorem actual_reset:
 is_zero(Store.acc 41544%num(A.lane_store view))=false ->
 Store.acc 41960%num(C.next_registers(V.view_state view))=from_nat 2 3.
Proof. move=>Reset. by rewrite next_priority Reset. Qed.
Theorem actual_hold:
 is_zero(Store.acc 41544%num(A.lane_store view))=true ->
 is_zero(Store.acc 42680%num(A.lane_store view))=true ->
 is_zero(Store.acc 42818%num(A.lane_store view))=true ->
 is_zero(Store.acc 42916%num(A.lane_store view))=true ->
 is_zero(Store.acc 43018%num(A.lane_store view))=true ->
 Store.acc 41960%num(C.next_registers(V.view_state view))=low 2(Store.acc 41960%num(A.lane_store view)).
Proof.
 move=>Reset Trap Mret Sret Uret.
 have[_ U]:=P.node_legacy _ _ _ _ _ _ _(V.view_nodes view 42919%num(@Emux VarOrder.T(@Eref VarOrder.T 43018%num)(@Eref VarOrder.T 43021%num)(@Eref VarOrder.T 41960%num))ltac:(member))Logic.eq_refl.
 rewrite P.value_mux Uret !P.value_ref in U. cbn[LoFirrtl.type_of_fexpr]in U.
 rewrite(B.field_type view 43021%num(Fuint 2)ltac:(cbn[B.fields List.In];tauto))(B.field_type view 41960%num(Fuint 2)ltac:(cbn[B.fields List.In];tauto))in U.
 change(Store.acc 42919%num(A.lane_store view)=C.fit(Fuint 2)(zext 0(Store.acc 41960%num(A.lane_store view))))in U. rewrite zext0 in U.
 have[_ S]:=P.node_legacy _ _ _ _ _ _ _(V.view_nodes view 42819%num(@Emux VarOrder.T(@Eref VarOrder.T 42916%num)(@Eref VarOrder.T 42920%num)(@Eref VarOrder.T 42919%num))ltac:(member))Logic.eq_refl.
 rewrite P.value_mux Sret !P.value_ref in S. cbn[LoFirrtl.type_of_fexpr]in S.
 rewrite(B.field_type view 42920%num(Fuint 2)ltac:(cbn[B.fields List.In];tauto))(B.field_type view 42919%num(Fuint 2)ltac:(cbn[B.fields List.In];tauto))in S.
 change(Store.acc 42819%num(A.lane_store view)=C.fit(Fuint 2)(zext 0(Store.acc 42919%num(A.lane_store view))))in S. rewrite zext0 in S.
 have[_ M]:=P.node_legacy _ _ _ _ _ _ _(V.view_nodes view 42689%num(@Emux VarOrder.T(@Eref VarOrder.T 42818%num)(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 42819%num))ltac:(member))Logic.eq_refl.
 rewrite P.value_mux Mret !P.value_ref in M. cbn[LoFirrtl.type_of_fexpr]in M.
 rewrite(B.field_type view 42819%num(Fuint 2)ltac:(cbn[B.fields List.In];tauto))in M.
 change(Store.acc 42689%num(A.lane_store view)=C.fit(Fuint 2)(zext 0(Store.acc 42819%num(A.lane_store view))))in M. rewrite zext0 in M.
 have[_ T]:=P.node_legacy _ _ _ _ _ _ _(V.view_nodes view 41959%num(@Emux VarOrder.T(@Eref VarOrder.T 42680%num)(@Eref VarOrder.T 42690%num)(@Eref VarOrder.T 42689%num))ltac:(member))Logic.eq_refl.
 rewrite P.value_mux Trap !P.value_ref in T. cbn[LoFirrtl.type_of_fexpr]in T.
 rewrite(B.field_type view 42690%num(Fuint 2)ltac:(cbn[B.fields List.In];tauto))(B.field_type view 42689%num(Fuint 2)ltac:(cbn[B.fields List.In];tauto))in T.
 change(Store.acc 41959%num(A.lane_store view)=C.fit(Fuint 2)(zext 0(Store.acc 42689%num(A.lane_store view))))in T. rewrite zext0 in T.
 by rewrite next_priority Reset T M S U !P.fit_idempotent P.fit_uint_low(low_low _(leqnn 2)).
Qed.
End Actual.
End IMPrivilegeHoldControl.
Print Assumptions IMPrivilegeHoldControl.actual_reset.
Print Assumptions IMPrivilegeHoldControl.actual_hold.
