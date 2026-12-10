From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel NutCoreStatic.
From NutProof Require Import UIntResetMuxZero DUTMTrapCSRBindings RFInitializationBase ParameterizedRFTransitionCone MscratchWriteOwnerSignal ReferenceMemoryZeroWriteValues MscratchWriteOwnerZero.
Module DUTMTrapCSRZeroStep.
Module B:=DUTMTrapCSRBindings.DUTMTrapCSRBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module W:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Module Z:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env TE.vtyp.
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Lemma initial_known k delay:B.target k delay\in nut_initial_known.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma pending_frame k delay:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets(B.target k delay))nut_pending.
Proof. apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=>Member. exact(nut_pending_targets_disjoint_initial_known(B.target k delay)Member(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (initial_known k delay))). Qed.
Lemma fit_zero width word:is_zero word=true ->C.fit(Fuint width)word=zeros width.
Proof. move=>Zero. have Z:=W.zero_fit(Fuint width)word Zero. have Width:size(C.fit(Fuint width)word)=width by rewrite P.fit_uint_low size_low. have Result:=is_zero_zeros Z. by rewrite Width in Result. Qed.
Theorem first_zero choices reset_inputs initial phase inputs states(view:V.edge_view choices phase initial inputs states)k delay:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->Store.acc(B.target k delay)(A.lane_store view)=zeros 64.
Proof.
 move=>Init.
 have[state[Root[_ Next]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts(B.target k delay)64 41545%num(B.decl_prefix k delay)(B.decl_suffix k delay)Logic.eq_refl(B.decl_split k delay)(B.decl_after k delay)(pending_frame k delay)Init.
 have Carry:=A.lane_current_carry view(B.target k delay)64 41545%num(B.decl_prefix k delay)(B.decl_suffix k delay)state Root(B.decl_split k delay)(B.decl_after k delay)(pending_frame k delay).
 by rewrite Carry Next.
Qed.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem update_zero k:
 is_zero(Store.acc 43804%num(A.lane_store view))=true ->is_zero(Store.acc 42680%num(A.lane_store view))=true ->Store.acc(B.reg k)(A.lane_store view)=zeros 64 ->is_zero(Store.acc(B.update k)(A.lane_store view))=true.
Proof.
 move=>NoWrite NoTrap Current. destruct k;cbn[B.reg B.update]in Current|-*.
 - have Guard:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43827%num 43804%num 43832%num ltac:(member)NoWrite.
   have Old:is_zero(Store.acc 41885%num(A.lane_store view))=true by rewrite Current zeros_is_zero.
   have Soft:=Z.mux_zero view 42683%num 43827%num 43826%num 41885%num ltac:(rewrite Guard;exact Old)(V.view_nodes view 42683%num(@Emux VarOrder.T(@Eref VarOrder.T 43827%num)(@Eref VarOrder.T 43826%num)(@Eref VarOrder.T 41885%num))ltac:(member)).
   exact(Z.mux_zero view 41990%num 42680%num 42684%num 42683%num ltac:(rewrite NoTrap;exact Soft)(V.view_nodes view 41990%num(@Emux VarOrder.T(@Eref VarOrder.T 42680%num)(@Eref VarOrder.T 42684%num)(@Eref VarOrder.T 42683%num))ltac:(member))).
 - have Guard:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43972%num 43804%num 43977%num ltac:(member)NoWrite.
   have Old:is_zero(Store.acc 41883%num(A.lane_store view))=true by rewrite Current zeros_is_zero.
   have Soft:=Z.mux_zero view 42685%num 43972%num 43971%num 41883%num ltac:(rewrite Guard;exact Old)(V.view_nodes view 42685%num(@Emux VarOrder.T(@Eref VarOrder.T 43972%num)(@Eref VarOrder.T 43971%num)(@Eref VarOrder.T 41883%num))ltac:(member)).
   exact(Z.mux_zero view 41992%num 42680%num 42686%num 42685%num ltac:(rewrite NoTrap;exact Soft)(V.view_nodes view 41992%num(@Emux VarOrder.T(@Eref VarOrder.T 42680%num)(@Eref VarOrder.T 42686%num)(@Eref VarOrder.T 42685%num))ltac:(member))).
Qed.
Lemma next_value k delay:
 Store.acc(B.target k delay)(C.next_registers(V.view_state view))=C.fit(Fuint 64)(C.value(B.driver k delay)(A.lane_store view)(V.view_types view)).
Proof.
 have[word[Value Next]]:=A.lane_driver_value view(B.target k delay)64 41545%num(B.decl_prefix k delay)(B.decl_suffix k delay)(B.drive_prefix k delay)(B.drive_suffix k delay)(B.driver k delay)(B.decl_split k delay)(B.drive_split k delay)(B.is_reg k delay)(B.decl_before k delay)(B.decl_after k delay)(B.drive_after k delay).
 rewrite(F.invalid_free_value(B.driver k delay)choices phase[::](F.ConnectionBody(B.target k delay))(A.lane_store view)(V.view_types view)ltac:(destruct delay;reflexivity))in Value.
 injection Value as Same. by rewrite -Same in Next.
Qed.
Theorem next_zero k:
 is_zero(Store.acc 43804%num(A.lane_store view))=true ->
 (is_zero(Store.acc 41544%num(A.lane_store view))=true ->is_zero(Store.acc 42680%num(A.lane_store view))=true) ->
 Store.acc(B.reg k)(A.lane_store view)=zeros 64 ->forall delay,Store.acc(B.target k delay)(C.next_registers(V.view_state view))=zeros 64.
Proof.
 move=>NoWrite NoTrap Current delay. rewrite(next_value k delay). apply fit_zero. destruct delay.
 - cbn[B.driver]. by rewrite P.value_ref Current zeros_is_zero.
 - unfold B.driver. apply UIntResetMuxZero.UIntResetMuxZero.value_zero_on_clear;first reflexivity.
   move=>Reset. exact(update_zero k NoWrite(NoTrap Reset)Current).
Qed.
End Actual.
End DUTMTrapCSRZeroStep.
Print Assumptions DUTMTrapCSRZeroStep.update_zero.
Print Assumptions DUTMTrapCSRZeroStep.next_zero.
