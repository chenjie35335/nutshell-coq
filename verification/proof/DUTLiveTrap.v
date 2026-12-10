From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTLiveTrapBindings DUTTrapRedirect DUTMisalignmentException EffectiveWriteIntent EffectiveWriteIntentBindings.
Module DUTLiveTrap.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply DUTLiveTrapBindings.DUTLiveTrapBindings.control_equation_pending;cbn[DUTLiveTrapBindings.DUTLiveTrapBindings.control_equation_statements List.In];tauto.
Ltac trap_member := apply DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_pending;cbn[DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma instr_valid :
 Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 41496%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Live Flush.
 have T7951:=EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.field_type view 7951%num(Fuint 1)ltac:(cbn[EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.fields List.In];tauto).
 have T8009:=EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.field_type view 8009%num(Fuint 1)ltac:(cbn[EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.fields List.In];tauto).
 have Eq41799:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41799%num (@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 7951%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member).
 have [T41799 E41799]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 41799%num _ Eq41799 (erefl true).
 change(TE.vtyp 41799%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T41799.
 rewrite value_binary in E41799. cbn[LoFirrtl.type_of_fexpr]in E41799.
 rewrite T7951 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Flush in E41799.
 change(Store.acc 41799%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in E41799.
 have Eq41495:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41495%num (@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 8009%num)(@Eref VarOrder.T 41799%num))ltac:(member).
 have [_ E41495]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 41495%num _ Eq41495 (erefl true).
 rewrite value_binary in E41495. cbn[LoFirrtl.type_of_fexpr]in E41495.
 rewrite T8009 T41799 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Live E41799 in E41495.
 change(Store.acc 41495%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in E41495.
 have T41496:=DUTTrapRedirect.DUTTrapRedirect.frontier_type view 41496%num(Fuint 1)ltac:(cbn[DUTTrapRedirectBindings.DUTTrapRedirectBindings.frontier List.In];tauto).
 have E41496:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41496%num 41495%num 1 ltac:(member)T41496.
 by rewrite E41496 E41495.
Qed.
Lemma exception_trap :
 Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 42038%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Live Flush Exception.
 have Eq42038:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42038%num (@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43251%num))ltac:(trap_member).
 have [T42038 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 42038%num _ Eq42038 (erefl true).
 change(TE.vtyp 42038%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T42038.
 have Eq42657:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42657%num (@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43327%num))ltac:(trap_member).
 have [T42657 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 42657%num _ Eq42657 (erefl true).
 change(TE.vtyp 42657%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T42657.
 have [intr Intr]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit view 42657%num (@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43327%num))ltac:(trap_member)T42657.
 have Eq43246:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43246%num (@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 42038%num)(@Eref VarOrder.T 42657%num))ltac:(trap_member).
 have [T43246 _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 43246%num _ Eq43246 (erefl true).
 cbn[LoFirrtl.type_of_fexpr]in T43246. rewrite T42038 T42657 in T43246.
 change(TE.vtyp 43246%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T43246.
 have Combined:=DUTTrapRedirect.DUTTrapRedirect.bor_value view 43246%num 42038%num 42657%num true intr ltac:(trap_member)T42038 T42657 Exception Intr.
 change(Store.acc 43246%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Combined.
 have T41496:=DUTTrapRedirect.DUTTrapRedirect.frontier_type view 41496%num(Fuint 1)ltac:(cbn[DUTTrapRedirectBindings.DUTTrapRedirectBindings.frontier List.In];tauto).
 exact(EffectiveWriteIntent.EffectiveWriteIntent.band_value view 42680%num 43246%num 41496%num true true ltac:(trap_member)T43246 T41496 Combined(instr_valid Live Flush)).
Qed.
Theorem misalignment_redirect :
 Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 (Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] \/ Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]) ->
 Store.acc 41699%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof. move=>Live Flush Fault. apply(DUTTrapRedirect.DUTTrapRedirect.trap_redirect view). exact(exception_trap Live Flush(DUTMisalignmentException.DUTMisalignmentException.misalignment_exception view Fault)). Qed.
End Actual.
Print Assumptions instr_valid.
Print Assumptions exception_trap.
Print Assumptions misalignment_redirect.
End DUTLiveTrap.
