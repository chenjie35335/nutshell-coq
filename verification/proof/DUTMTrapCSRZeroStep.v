From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel NutCoreStatic.
From NutProof Require Import UIntResetMuxZero DUTMTrapCSRBindings RFInitializationBase ParameterizedRFTransitionCone MscratchWriteOwnerSignal ReferenceMemoryZeroWriteValues MscratchWriteOwnerZero.
Module DUTMTrapCSRZeroStep.









Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.pending;cbn[NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.statements List.In];tauto.
Lemma initial_known k delay:NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.target k delay\in nut_initial_known.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma pending_frame k delay:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.target k delay))nut_pending.
Proof. apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=>Member. exact(nut_pending_targets_disjoint_initial_known(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.target k delay)Member(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (initial_known k delay))). Qed.
Lemma fit_zero width word:is_zero word=true ->firrtl.LoCircuit.LoCircuit.fit(Fuint width)word=zeros width.
Proof. move=>Zero. have Z:=NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit(Fuint width)word Zero. have Width:size(firrtl.LoCircuit.LoCircuit.fit(Fuint width)word)=width by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. have Result:=is_zero_zeros Z. by rewrite Width in Result. Qed.
Theorem first_zero choices reset_inputs initial phase inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states)k delay:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->Store.acc(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.target k delay)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=>Init.
 have[state[Root[_ Next]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.target k delay)64 41545%num(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_prefix k delay)(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_suffix k delay)Logic.eq_refl(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_split k delay)(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_after k delay)(pending_frame k delay)Init.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.target k delay)64 41545%num(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_prefix k delay)(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_suffix k delay)state Root(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_split k delay)(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_after k delay)(pending_frame k delay).
 by rewrite Carry Next.
Qed.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem update_zero k:
 is_zero(Store.acc 43804%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 42680%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->Store.acc(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.reg k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->is_zero(Store.acc(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.update k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>NoWrite NoTrap Current. destruct k;cbn[NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.reg NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.update]in Current|-*.
 - have Guard:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43827%num 43804%num 43832%num ltac:(member)NoWrite.
   have Old:is_zero(Store.acc 41885%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Current zeros_is_zero.
   have Soft:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 42683%num 43827%num 43826%num 41885%num ltac:(rewrite Guard;exact Old)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42683%num(@Emux VarOrder.T(@Eref VarOrder.T 43827%num)(@Eref VarOrder.T 43826%num)(@Eref VarOrder.T 41885%num))ltac:(member)).
   exact(NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 41990%num 42680%num 42684%num 42683%num ltac:(rewrite NoTrap;exact Soft)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41990%num(@Emux VarOrder.T(@Eref VarOrder.T 42680%num)(@Eref VarOrder.T 42684%num)(@Eref VarOrder.T 42683%num))ltac:(member))).
 - have Guard:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43972%num 43804%num 43977%num ltac:(member)NoWrite.
   have Old:is_zero(Store.acc 41883%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Current zeros_is_zero.
   have Soft:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 42685%num 43972%num 43971%num 41883%num ltac:(rewrite Guard;exact Old)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42685%num(@Emux VarOrder.T(@Eref VarOrder.T 43972%num)(@Eref VarOrder.T 43971%num)(@Eref VarOrder.T 41883%num))ltac:(member)).
   exact(NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 41992%num 42680%num 42686%num 42685%num ltac:(rewrite NoTrap;exact Soft)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41992%num(@Emux VarOrder.T(@Eref VarOrder.T 42680%num)(@Eref VarOrder.T 42686%num)(@Eref VarOrder.T 42685%num))ltac:(member))).
Qed.
Lemma next_value k delay:
 Store.acc(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.target k delay)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(firrtl.LoCircuit.LoCircuit.value(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.driver k delay)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
Proof.
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.target k delay)64 41545%num(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_prefix k delay)(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_suffix k delay)(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_prefix k delay)(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_suffix k delay)(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.driver k delay)(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_split k delay)(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_split k delay)(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.is_reg k delay)(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_before k delay)(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_after k delay)(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_after k delay).
 rewrite(firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.driver k delay)choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.target k delay))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)ltac:(destruct delay;reflexivity))in Value.
 injection Value as Same. by rewrite -Same in Next.
Qed.
Theorem next_zero k:
 is_zero(Store.acc 43804%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 (is_zero(Store.acc 41544%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 42680%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true) ->
 Store.acc(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.reg k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->forall delay,Store.acc(NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.target k delay)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 64.
Proof.
 move=>NoWrite NoTrap Current delay. rewrite(next_value k delay). apply fit_zero. destruct delay.
 - cbn[NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.driver]. by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Current zeros_is_zero.
 - unfold NutProof.DUTMTrapCSRBindings.DUTMTrapCSRBindings.driver. apply UIntResetMuxZero.UIntResetMuxZero.value_zero_on_clear;first reflexivity.
   move=>Reset. exact(update_zero k NoWrite(NoTrap Reset)Current).
Qed.
End Actual.
End DUTMTrapCSRZeroStep.
Print Assumptions DUTMTrapCSRZeroStep.update_zero.
Print Assumptions DUTMTrapCSRZeroStep.next_zero.
