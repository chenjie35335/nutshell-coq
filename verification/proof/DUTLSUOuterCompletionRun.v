From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTLSUOuterCompletion DUTLSULegalInputRun DUTLSUInactiveRequests DUTLSUNonAtomicInput DUTLSUFunctionWidthBindings SevenBitProjection ActualRegisterLane.
Module DUTLSUOuterCompletionRun.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices} {inputs:seq (VarOrder.T*seq bits)} {initial:LoCircuit.LoCircuit.circuit_state}
 {sample:seq (VarOrder.T*bits)} {samples future:seq (seq (VarOrder.T*bits))} {final phase previous edge_inputs}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs final).
Hypothesis Whole:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future.
Hypothesis Initialize:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Run:LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num(sample::samples)initial=Some final.
Theorem no_sc :Store.acc 44996%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 case Active:(is_zero(Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - have [_ [_ SC]]:=DUTLSUInactiveRequests.DUTLSUInactiveRequests.inactive_requests view Active. exact SC.
 - have Clear:=DUTLSULegalInputRun.DUTLSULegalInputRun.prefix_active_non_atomic choices inputs initial sample samples future final phase previous edge_inputs view Whole Initialize Along Run Active.
   have [b0[b1[b2[b3[b4[b6 Word]]]]]]:=SevenBitProjection.SevenBitProjection.fit7_bit5_clear _ Clear.
   have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41569%num 7966%num 7
    ltac:(apply DUTLSUFunctionWidthBindings.DUTLSUFunctionWidthBindings.member_pending;cbn[DUTLSUFunctionWidthBindings.DUTLSUFunctionWidthBindings.statements List.In];tauto)
    ltac:(apply DUTLSUFunctionWidthBindings.DUTLSUFunctionWidthBindings.wire_type;cbn[DUTLSUFunctionWidthBindings.DUTLSUFunctionWidthBindings.wires List.In];tauto).
   have Function:Store.acc 41569%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::b0;b1;b2;b3;b4;false;b6]by rewrite Alias Word.
   have [_ [_ SC]]:=DUTLSUNonAtomicInput.DUTLSUNonAtomicInput.non_atomic_requests choices phase previous edge_inputs final view b0 b1 b2 b3 b4 b6 Function. exact SC.
Qed.
Theorem incomplete :Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 45257%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 41741%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> PF Read Write Inner.
 have [state[Root Idle]]:=DUTLSULegalInputRun.DUTLSULegalInputRun.execute_idle choices inputs initial sample samples future final Whole Initialize Along Run.
 have Actual:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Actual. inversion Actual;subst state.
 exact(DUTLSUOuterCompletion.DUTLSUOuterCompletion.idle_incomplete view Idle no_sc PF Read Write Inner).
Qed.
End Actual.
Print Assumptions no_sc.
Print Assumptions incomplete.
End DUTLSUOuterCompletionRun.
