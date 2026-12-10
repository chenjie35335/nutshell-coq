From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemorySuccessfulReportOrigin.
Module EXMemoryPendingPreviousIncomplete.
Lemma old_ex_requires_incomplete k source tokens owner:
 owner<k ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k source tokens)=Some owner ->
 is_zero(Store.acc 8256%num source)=true.
Proof.
 move=> Bound Slot. unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens in Slot.
 cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token]in Slot.
 case Reset:(is_zero(Store.acc 1297%num source))in Slot;last discriminate Slot.
 case Flush:(is_zero(Store.acc 8381%num source))in Slot;last discriminate Slot.
 case Issue:(is_zero(Store.acc 8324%num source))in Slot.
 - case Consume:(is_zero(Store.acc 8256%num source))in Slot;[exact Consume|discriminate Slot].
 - injection Slot as Same. subst owner. rewrite ltnn in Bound. discriminate Bound.
Qed.
Theorem pending_previous_incomplete q choices inputs initial k older edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output ->
 is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists n oldest sample ptokens pstores pentry plabels pcache pquery poutput,
 exists before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle n)oldest sample older,
 k=n.+1 /\
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n oldest sample older before ptokens pstores pentry plabels pcache pquery poutput /\
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true.
Proof.
 move=> Initialize Along Support E Busy.
 have Joint:=EXMemorySuccessfulReportOrigin.EXMemorySuccessfulReportOrigin.same_joint _ _ _ _ _ _ _ _ view _ _ _ _ _ _ _ E.
 have Owned:=EXMemoryNormalPendingOwner.EXMemoryNormalPendingOwner.pending_same_ex_owner q choices inputs initial k older edge_inputs states view tokens stores entry labels cache query output Initialize Along Support E.
 destruct(Owned Busy)as[e[owner[Entry[Token[Slot WB]]]]].
 have Witness:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.same_history_capture_witness _ _ _ _ _ _ Joint e Entry.
 have Bound:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed_token_bound _ _ _ _ Witness Token.
 have Age:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.capture_earlier _ _ _ _ _ _ Joint e Entry.
 destruct E as[initial_inputs edge_inputs states view First Prefix FirstHistory
 |n old i0 s0 i1 s1 ptokens pstores pentry plabels pcache pquery poutput v0 v1 PE Prefix NextHistory].
 - have[_[Inner Rest]]:=EXMemoryPendingControlInitial.EXMemoryPendingControlInitial.first_physical_control _ _ _ _ _ _ view First.
   rewrite Inner in Busy. discriminate Busy.
 - have Earlier:owner<n.
   { rewrite ltnS in Age. exact(leq_trans Bound Age). }
   have Incomplete:=old_ex_requires_incomplete n(ActualRegisterLane.ActualRegisterLane.lane_store v0)ptokens owner Earlier Slot.
   exists n,old,i0,ptokens,pstores,pentry,plabels,pcache,pquery,poutput,v0.
   exact(conj Logic.eq_refl(conj PE Incomplete)).
Qed.
Print Assumptions pending_previous_incomplete.
End EXMemoryPendingPreviousIncomplete.
