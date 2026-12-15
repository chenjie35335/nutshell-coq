From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel NutCoreStatic.
From NutProof Require Import DUTSupervisorCSRBindings RFInitializationBase ParameterizedRFTransitionCone MscratchWriteOwnerSignal ReferenceMemoryZeroWriteValues MscratchWriteOwnerZero.
Module DUTSupervisorCSRZeroStep.









Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.pending;cbn[NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.statements List.In];tauto.
Lemma initial_known k delay:NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.target k delay\in nut_initial_known.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma pending_frame k delay:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.target k delay))nut_pending.
Proof. apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=>Member. exact(nut_pending_targets_disjoint_initial_known(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.target k delay)Member(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (initial_known k delay))). Qed.
Lemma fit_zero width word:is_zero word=true ->firrtl.LoCircuit.LoCircuit.fit(Fuint width)word=zeros width.
Proof. move=>Zero. have Z:=NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit(Fuint width)word Zero. have Width:size(firrtl.LoCircuit.LoCircuit.fit(Fuint width)word)=width by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. have Result:=is_zero_zeros Z. by rewrite Width in Result. Qed.
Theorem first_zero choices reset_inputs initial phase inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states)k delay:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->Store.acc(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.target k delay)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=>Init.
 have[state[Root[_ Next]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.target k delay)64 41545%num(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.decl_prefix k delay)(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.decl_suffix k delay)Logic.eq_refl(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.decl_split k delay)(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.decl_after k delay)(pending_frame k delay)Init.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.target k delay)64 41545%num(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.decl_prefix k delay)(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.decl_suffix k delay)state Root(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.decl_split k delay)(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.decl_after k delay)(pending_frame k delay).
 by rewrite Carry Next.
Qed.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem update_zero k:
 is_zero(Store.acc 43804%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 42784%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.reg k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 is_zero(Store.acc(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.update k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>NoWrite NoSTrap Current. destruct k;cbn[NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.reg NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.update]in Current|-*.
 - have Guard:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43979%num 43804%num 43984%num ltac:(member)NoWrite.
   have Old:is_zero(Store.acc 41873%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Current zeros_is_zero.
   have Soft:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 42691%num 43979%num 43978%num 41873%num ltac:(rewrite Guard;exact Old)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42691%num(@Emux VarOrder.T(@Eref VarOrder.T 43979%num)(@Eref VarOrder.T 43978%num)(@Eref VarOrder.T 41873%num))ltac:(member)).
   have Hard:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 42692%num 42784%num 42806%num 42691%num ltac:(rewrite NoSTrap;exact Soft)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42692%num(@Emux VarOrder.T(@Eref VarOrder.T 42784%num)(@Eref VarOrder.T 42806%num)(@Eref VarOrder.T 42691%num))ltac:(member)).
   exact(NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 41970%num 42680%num 42692%num 42691%num ltac:(destruct(is_zero(Store.acc 42680%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));[exact Soft|exact Hard])(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41970%num(@Emux VarOrder.T(@Eref VarOrder.T 42680%num)(@Eref VarOrder.T 42692%num)(@Eref VarOrder.T 42691%num))ltac:(member))).
 - have Guard:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43798%num 43804%num 43803%num ltac:(member)NoWrite.
   have Old:is_zero(Store.acc 41877%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Current zeros_is_zero.
   have Soft:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 42693%num 43798%num 43797%num 41877%num ltac:(rewrite Guard;exact Old)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42693%num(@Emux VarOrder.T(@Eref VarOrder.T 43798%num)(@Eref VarOrder.T 43797%num)(@Eref VarOrder.T 41877%num))ltac:(member)).
   have Hard:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 42694%num 42784%num 42795%num 42693%num ltac:(rewrite NoSTrap;exact Soft)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42694%num(@Emux VarOrder.T(@Eref VarOrder.T 42784%num)(@Eref VarOrder.T 42795%num)(@Eref VarOrder.T 42693%num))ltac:(member)).
   exact(NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.mux_zero view 41969%num 42680%num 42694%num 42693%num ltac:(destruct(is_zero(Store.acc 42680%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));[exact Soft|exact Hard])(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41969%num(@Emux VarOrder.T(@Eref VarOrder.T 42680%num)(@Eref VarOrder.T 42694%num)(@Eref VarOrder.T 42693%num))ltac:(member))).
Qed.
Lemma next_value k delay:
 Store.acc(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.target k delay)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(firrtl.LoCircuit.LoCircuit.value(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.driver k delay)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
Proof.
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.target k delay)64 41545%num(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.decl_prefix k delay)(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.decl_suffix k delay)(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.drive_prefix k delay)(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.drive_suffix k delay)(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.driver k delay)(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.decl_split k delay)(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.drive_split k delay)(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.is_reg k delay)(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.decl_before k delay)(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.decl_after k delay)(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.drive_after k delay).
 rewrite(firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.driver k delay)choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.target k delay))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)ltac:(destruct delay;reflexivity))in Value.
 injection Value as Same. by rewrite -Same in Next.
Qed.
Theorem next_zero k:
 is_zero(Store.acc 43804%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 42784%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.reg k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 forall delay,Store.acc(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.target k delay)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 64.
Proof.
 move=>NoWrite NoSTrap Current delay. rewrite(next_value k delay). apply fit_zero.
 destruct delay.
 - cbn[NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.driver]. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Current zeros_is_zero. reflexivity.
 - have Update:=update_zero k NoWrite NoSTrap Current.
   cbn[NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.driver]. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
   cbn[LoFirrtl.type_of_fexpr].
   destruct(TE.vtyp(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.update k)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view));try reflexivity;
   case:(~~is_zero(Store.acc 41544%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));
   first[exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ Update)|exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext _ _ Update)|apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext;reflexivity|apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext;reflexivity|exact Update|reflexivity].
Qed.
End Actual.
End DUTSupervisorCSRZeroStep.
Print Assumptions DUTSupervisorCSRZeroStep.update_zero.
Print Assumptions DUTSupervisorCSRZeroStep.next_zero.
