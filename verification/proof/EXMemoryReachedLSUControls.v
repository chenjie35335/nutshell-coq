From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTMemoryReachedView DUTLSULegalInputRun DUTLSUConditionalIdleEdge SevenBitProjection.
Module EXMemoryReachedLSUControls.
Theorem reached_active_controls choices inputs initial id source:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)id source ->
 is_zero(Store.acc 41573%num source)=false ->
 Store.acc 44938%num source=[::false;false;false] /\
 exists b0 b1 b2 b3 b4 b6,Store.acc 41569%num source=[::b0;b1;b2;b3;b4;false;b6].
Proof.
 move=> Initialize Along Reached Active.
 destruct(DUTMemoryReachedView.DUTMemoryReachedView.reached_actual_view _ _ _ _ _ Reached)as[sample[rest[suffix[final[phase[previous[input[view[Whole[Run Source]]]]]]]]]].
 have ActiveView:is_zero(Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { rewrite -Source. exact Active. }
 have[state[Root Idle]]:=DUTLSULegalInputRun.DUTLSULegalInputRun.execute_idle choices inputs initial sample rest suffix final Whole Initialize Along Run.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. injection Root as Same. subst state.
 have Clear:=DUTLSULegalInputRun.DUTLSULegalInputRun.prefix_active_non_atomic choices inputs initial sample rest suffix final _ _ _ view Whole Initialize Along Run ActiveView.
 have[b0[b1[b2[b3[b4[b6 Function]]]]]]:=SevenBitProjection.SevenBitProjection.fit7_bit5_clear _ Clear.
 have Input:=DUTLSUConditionalIdleEdge.DUTLSUConditionalIdleEdge.input_function _ _ _ _ _ view.
 rewrite Function in Input. split.
 - rewrite Source. exact Idle.
 - exists b0,b1,b2,b3,b4,b6. rewrite Source. exact Input.
Qed.
Print Assumptions reached_active_controls.
End EXMemoryReachedLSUControls.
