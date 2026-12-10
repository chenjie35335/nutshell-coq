From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryCacheControlBindings DUTMemoryCacheTransition BooleanNodeZero BooleanNodeInactive ParameterizedRFTransitionCone.
Module DUTMemoryCacheControl.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTMemoryCacheControlBindings.DUTMemoryCacheControlBindings.member_pending;cbn[DUTMemoryCacheControlBindings.DUTMemoryCacheControlBindings.statements List.In];tauto.
Ltac typ:=apply DUTMemoryCacheControlBindings.DUTMemoryCacheControlBindings.wire_type;cbn[DUTMemoryCacheControlBindings.DUTMemoryCacheControlBindings.wires List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma idle_guard :Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->Store.acc 3490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Word. have Typ:TE.vtyp 3436%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by typ.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3490%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 3)[::false;false;false])(@Eref VarOrder.T 3436%num))ltac:(member).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node erefl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Typ Word in Value. exact Value.
Qed.
Theorem idle_launch_active :Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->
 is_zero(Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 is_zero(Store.acc 3515%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=> Word Busy. have Size:size(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 by rewrite Word.
 have Next:=DUTMemoryCacheTransition.DUTMemoryCacheTransition.next_state view Size.
 have Guard:=idle_guard Word.
 case Reset:(is_zero(Store.acc 59%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next;last by rewrite Next in Busy.
 unfold DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3435,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3489,DUTMemoryCacheTransitionView.DUTMemoryCacheTransitionView.value_3436 in Next.
 rewrite Guard in Next. cbn[is_zero]in Next.
 case Launch:(is_zero(Store.acc 3515%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 rewrite Launch Word in Next. rewrite Next in Busy. discriminate Busy.
Qed.
Theorem idle_disables_response :Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->
 Store.acc 211%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Word.
 have TS:TE.vtyp 3436%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by typ.
 have NF:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3481%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 3432%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member).
 have TF:=proj1 NF. cbn[LoFirrtl.type_of_fexpr]in TF.
 have NW:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3482%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 3436%num)(@Econst VarOrder.T(Fuint 3)[::true;false;true]))ltac:(member).
 have TW:=proj1 NW. cbn[LoFirrtl.type_of_fexpr]in TW.
 have NA:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3442%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3482%num)(@Eref VarOrder.T 3481%num))ltac:(member).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ NW erefl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite TS Word in Value.
 have Zero:Store.acc 3482%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by exact Value.
 have Gate:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3442%num 3482%num 3481%num TW TF(or_introl Zero)NA.
 have Connection:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 211%num 3442%num 1 ltac:(member)ltac:(typ).
 by rewrite Connection Gate.
Qed.
Theorem launch_implies_request_fire :is_zero(Store.acc 3515%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 3517%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=> Active.
 have T213:TE.vtyp 213%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T58:TE.vtyp 58%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have NR:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3517%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 213%num)(@Eref VarOrder.T 58%num))ltac:(member).
 have TR:=proj1 NR. cbn[LoFirrtl.type_of_fexpr]in TR. rewrite T213 T58 in TR.
 have NF:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3516%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 3518%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member).
 have TF:=proj1 NF. cbn[LoFirrtl.type_of_fexpr]in TF.
 have NA:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3515%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3517%num)(@Eref VarOrder.T 3516%num))ltac:(member).
 case Zero:(is_zero(Store.acc 3517%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have Disabled:=BooleanNodeInactive.BooleanNodeInactive.and_inactive choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3515%num 3517%num 3516%num TR TF Zero NA.
 rewrite Disabled in Active. discriminate Active.
Qed.
End Actual.
Print Assumptions idle_launch_active.
Print Assumptions idle_disables_response.
Print Assumptions launch_implies_request_fire.
End DUTMemoryCacheControl.
