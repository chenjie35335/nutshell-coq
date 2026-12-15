From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel NutCoreStatic.
From NutProof Require Import UIntResetMuxZero DUTTValCSRBindings RFInitializationBase ParameterizedRFTransitionCone MscratchWriteOwnerSignal ReferenceMemoryZeroWriteValues MscratchWriteOwnerZero.
Module DUTTValCSRZeroStep.









Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply NutProof.DUTTValCSRBindings.DUTTValCSRBindings.pending;cbn[NutProof.DUTTValCSRBindings.DUTTValCSRBindings.statements List.In];tauto.
Lemma initial_known k delay:NutProof.DUTTValCSRBindings.DUTTValCSRBindings.target k delay\in nut_initial_known.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma pending_frame k delay:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.target k delay))nut_pending.
Proof. apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=>Member. exact(nut_pending_targets_disjoint_initial_known(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.target k delay)Member(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (initial_known k delay))). Qed.
Lemma fit_zero width word:is_zero word=true ->firrtl.LoCircuit.LoCircuit.fit(Fuint width)word=zeros width.
Proof. move=>Zero. have Z:=NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit(Fuint width)word Zero. have Width:size(firrtl.LoCircuit.LoCircuit.fit(Fuint width)word)=width by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. have Result:=is_zero_zeros Z. by rewrite Width in Result. Qed.
Theorem first_zero choices reset_inputs initial phase inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states)k delay:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->Store.acc(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.target k delay)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=>Init.
 have[state[Root[_ Next]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.target k delay)64 41545%num(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.decl_prefix k delay)(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.decl_suffix k delay)Logic.eq_refl(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.decl_split k delay)(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.decl_after k delay)(pending_frame k delay)Init.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.target k delay)64 41545%num(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.decl_prefix k delay)(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.decl_suffix k delay)state Root(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.decl_split k delay)(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.decl_after k delay)(pending_frame k delay).
 by rewrite Carry Next.
Qed.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem update_zero k:
 is_zero(Store.acc 43804%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 42680%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 43618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 43598%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.reg k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->is_zero(Store.acc(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.update k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>NoWrite NoTrap NoPF NoMis Current. destruct k;cbn[NutProof.DUTTValCSRBindings.DUTTValCSRBindings.reg NutProof.DUTTValCSRBindings.DUTTValCSRBindings.update]in Current|-*.
 - have Guard:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43910%num 43804%num 43915%num ltac:(member)NoWrite.
   have Old:is_zero(Store.acc 41871%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Current zeros_is_zero.
   have Soft:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 43616%num 43910%num 43909%num 41871%num ltac:(rewrite Guard;exact Old)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43616%num(@Emux VarOrder.T(@Eref VarOrder.T 43910%num)(@Eref VarOrder.T 43909%num)(@Eref VarOrder.T 41871%num))ltac:(member)).
   have Page:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 42687%num 43618%num 43617%num 43616%num ltac:(rewrite NoPF;exact Soft)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42687%num(@Emux VarOrder.T(@Eref VarOrder.T 43618%num)(@Eref VarOrder.T 43617%num)(@Eref VarOrder.T 43616%num))ltac:(member)).
   exact(NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 41968%num 42680%num 42688%num 42687%num ltac:(rewrite NoTrap;exact Page)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41968%num(@Emux VarOrder.T(@Eref VarOrder.T 42680%num)(@Eref VarOrder.T 42688%num)(@Eref VarOrder.T 42687%num))ltac:(member))).
 - have Guard:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43820%num 43804%num 43825%num ltac:(member)NoWrite.
   have Old:is_zero(Store.acc 41881%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Current zeros_is_zero.
   have Soft:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 43619%num 43820%num 43819%num 41881%num ltac:(rewrite Guard;exact Old)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43619%num(@Emux VarOrder.T(@Eref VarOrder.T 43820%num)(@Eref VarOrder.T 43819%num)(@Eref VarOrder.T 41881%num))ltac:(member)).
   have Page:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 43596%num 43618%num 43620%num 43619%num ltac:(rewrite NoPF;exact Soft)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43596%num(@Emux VarOrder.T(@Eref VarOrder.T 43618%num)(@Eref VarOrder.T 43620%num)(@Eref VarOrder.T 43619%num))ltac:(member)).
   have Mis:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 42681%num 43598%num 43597%num 43596%num ltac:(rewrite NoMis;exact Page)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42681%num(@Emux VarOrder.T(@Eref VarOrder.T 43598%num)(@Eref VarOrder.T 43597%num)(@Eref VarOrder.T 43596%num))ltac:(member)).
   exact(NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 41991%num 42680%num 42682%num 42681%num ltac:(rewrite NoTrap;exact Mis)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41991%num(@Emux VarOrder.T(@Eref VarOrder.T 42680%num)(@Eref VarOrder.T 42682%num)(@Eref VarOrder.T 42681%num))ltac:(member))).
Qed.
Lemma next_value k delay:
 Store.acc(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.target k delay)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(firrtl.LoCircuit.LoCircuit.value(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.driver k delay)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
Proof.
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.target k delay)64 41545%num(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.decl_prefix k delay)(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.decl_suffix k delay)(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.drive_prefix k delay)(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.drive_suffix k delay)(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.driver k delay)(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.decl_split k delay)(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.drive_split k delay)(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.is_reg k delay)(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.decl_before k delay)(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.decl_after k delay)(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.drive_after k delay).
 rewrite(firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.driver k delay)choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.target k delay))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)ltac:(destruct delay;reflexivity))in Value.
 injection Value as Same. by rewrite -Same in Next.
Qed.
Theorem next_zero k:
 is_zero(Store.acc 43804%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 (is_zero(Store.acc 41544%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 42680%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\is_zero(Store.acc 43618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\is_zero(Store.acc 43598%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true) ->
 Store.acc(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.reg k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->forall delay,Store.acc(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.target k delay)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 64.
Proof.
 move=>NoWrite NoTrap Current delay. rewrite(next_value k delay). apply fit_zero. destruct delay.
 - cbn[NutProof.DUTTValCSRBindings.DUTTValCSRBindings.driver]. by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Current zeros_is_zero.
 - unfold NutProof.DUTTValCSRBindings.DUTTValCSRBindings.driver. apply UIntResetMuxZero.UIntResetMuxZero.value_zero_on_clear;first reflexivity.
   move=>Reset. have[Trap[Page Mis]]:=NoTrap Reset. exact(update_zero k NoWrite Trap Page Mis Current).
Qed.
End Actual.
End DUTTValCSRZeroStep.
Print Assumptions DUTTValCSRZeroStep.update_zero.
Print Assumptions DUTTValCSRZeroStep.next_zero.
