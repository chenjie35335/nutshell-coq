From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryNormalCompletionRequestAncestor EXMemoryRetainedOwnerDeparture
 DUTLSUWaitingReportHold DUTLSUInnerStateFrame EXMemoryNormalPendingOwnerMinimalFacts.
Module EXMemoryNormalCompletionOwnerCases.
Module N:=EXMemoryNormalCompletionRequestAncestor.EXMemoryNormalCompletionRequestAncestor.
Module D:=EXMemoryRetainedOwnerDeparture.EXMemoryRetainedOwnerDeparture.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module F:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module CS:=EXMemoryCompletionLocalSources.EXMemoryCompletionLocalSources.
Lemma zero_ancestor_same q choices initial whole p finish:
 P.ancestor q choices initial whole 0 p finish ->p=finish.
Proof. move=>Chain. inversion Chain. reflexivity. Qed.
Lemma one_ancestor_link q choices initial whole p finish:
 P.ancestor q choices initial whole 1 p finish ->P.link q choices initial whole p finish.
Proof.
 move=>Chain. inversion Chain as[|m start middle last Link Rest];subst.
 have Same:=zero_ancestor_same _ _ _ _ _ _ Rest. subst middle. exact Link.
Qed.
(* A real busy successor rules out reset on this edge. The physical report
   entry is retained even if EX was canceled; do not confuse retention with
   continued EX ownership. *)
Theorem busy_link_entry_hold q choices inputs initial before after:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 P.link q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 Store.acc 45243%num(N.point_store before)=from_nat 2 2 ->
 is_zero(Store.acc 45243%num(N.point_store after))=false ->
 P.entry choices after=P.entry choices before.
Proof.
 move=>Initialize Along Link. destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 E Prefix History].
 cbn[N.point_store P.actual P.entry P.point_of]. move=>Mode Busy.
 have[Flow Window]:=F.execution_preserves_flow q choices inputs initial k older i0 s0 v0 tokens stores entry labels cache query output Initialize Along E.
 have Trace:=F.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have Carry:=DUTLSUInnerStateFrame.DUTLSUInnerStateFrame.current_carry choices _ _ _ _ _ _ _ v0 v1 DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.InnerState.
 cbn[DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.reg]in Carry.
 have NextBusy:is_zero(Store.acc 45243%num(C.next_registers(V.view_state v0)))=false by rewrite -Carry.
 have[Reset EXReset]:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.next_busy_resets
 q choices inputs initial k s0 tokens stores entry labels cache query output _ _ _ v0 Trace Flow NextBusy.
 have NonIdle:is_zero(Store.acc 45243%num(A.lane_store v0))=false by rewrite Mode.
 by rewrite(DUTLSUWaitingReportHold.DUTLSUWaitingReportHold.waiting_capture_hold v0 k tokens entry NonIdle)Reset.
Qed.
Theorem short_busy_ancestor_entry q choices inputs initial n response finish:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->n<2 ->
 P.ancestor q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n response finish ->
 Store.acc 45243%num(N.point_store response)=from_nat 2 2 ->
 is_zero(Store.acc 45243%num(N.point_store finish))=false ->
 P.entry choices finish=P.entry choices response.
Proof.
 move=>Initialize Along Bound Chain Mode Busy.
 have Cases:n= 0 \/n= 1 by move/ltP:Bound;lia.
 destruct Cases as[Zero|One].
 - subst n. have Same:=zero_ancestor_same _ _ _ _ _ _ Chain. by subst response.
 - subst n. have Link:=one_ancestor_link _ _ _ _ _ _ Chain.
   exact(busy_link_entry_hold q choices inputs initial response finish Initialize Along Link Mode Busy).
Qed.
Theorem normal_completion_request_owner_cases q choices inputs initial(p:P.point choices)owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 PF.actual_execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)p ->
 CS.completion_phase(N.point_store p) ->T.ex_token(P.tokens choices p)=Some owner ->
 exists n response credit captured id issue,n<2 /\
 P.ancestor q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)n response p /\
 PF.actual_execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response /\
 is_zero(Store.acc 1068%num(N.point_store response))=false /\
 P.cache choices response=Some credit /\P.entry choices response=Some captured /\
 P.entry choices p=Some captured /\J.capture_token captured=Some id /\
 P.stores choices response id=Some issue /\
 EXMemoryCacheRetainedOwnerOrigin.EXMemoryCacheRetainedOwnerOrigin.request_origin q choices initial
 (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)credit captured /\
 is_zero(Store.acc 3517%num(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store credit))=false /\
 (id=owner \/D.departure q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)captured id p).
Proof.
 move=>Initialize Along E Phase Slot.
 have[n[response[Bound[Chain[Actual[Mode Backend]]]]]]:=N.normal_phase_backend_ancestor q choices inputs initial p Initialize Along E Phase.
 have[credit[captured[id[issue[Cache[Entry[Token[At[Origin[Fire[Age[Chosen[Input[PFclear Accepted]]]]]]]]]]]]]]:=
 N.backend_point_request_origin q choices inputs initial response Initialize Along Actual Backend.
 have Busy:is_zero(Store.acc 45243%num(N.point_store p))=false.
 { destruct Phase as[[Word Response]|Word];rewrite Word;reflexivity. }
 have CurrentEntry:P.entry choices p=Some captured.
 { rewrite(short_busy_ancestor_entry q choices inputs initial n response p Initialize Along Bound Chain Mode Busy). exact Entry. }
 have Ownership:T.ex_token(P.tokens choices p)=Some id \/
 D.departure q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)captured id p.
 { destruct p as[k older edge_inputs states view tokens stores entry labels cache query output].
   exact(D.retained_owner_or_actual_departure q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
   k older edge_inputs states view tokens stores entry labels cache query output E captured id CurrentEntry Token). }
 exists n,response,credit,captured,id,issue.
 split;first exact Bound. split;first exact Chain. split;first exact Actual. split;first exact Backend.
 split;first exact Cache. split;first exact Entry. split;first exact CurrentEntry. split;first exact Token.
 split;first exact At. split;first exact Origin. split;first exact Fire.
 destruct Ownership as[Same|Departed];last by right.
 left. rewrite Slot in Same. injection Same as Same. symmetry;exact Same.
Qed.
Print Assumptions busy_link_entry_hold.
Print Assumptions short_busy_ancestor_entry.
Print Assumptions normal_completion_request_owner_cases.
End EXMemoryNormalCompletionOwnerCases.
