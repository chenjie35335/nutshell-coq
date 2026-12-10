From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingOwnerCausalStep EXMemoryNormalCompletionOwnerCases.
Module EXMemoryPendingOwnerCausalHistory.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module F:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module O:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module N:=EXMemoryNormalCompletionRequestAncestor.EXMemoryNormalCompletionRequestAncestor.
Definition actual_trap_ancestor q choices initial whole(finish:P.point choices):Prop:=
 exists n source next,
 P.link q choices initial whole source next /\P.ancestor q choices initial whole n next finish /\
 is_zero(Store.acc 42680%num(A.lane_store(P.actual choices source)))=false /\
 MemoryProofSupportLayers.MemoryProofSupportLayers.memory_window(A.lane_store(P.actual choices source)) /\
 is_zero(Store.acc 2%num(A.lane_store(P.actual choices source)))=true.
Lemma trap_ancestor_extend q choices initial whole p next:
 actual_trap_ancestor q choices initial whole p ->P.link q choices initial whole p next ->
 actual_trap_ancestor q choices initial whole next.
Proof.
 move=>[n[source[after[Link[Chain Cause]]]]]Last.
 exists(Nat.add n 1),source,after. split;first exact Link. split;last exact Cause.
 apply(P.compose q choices initial whole n 1 after p next Chain).
 eapply P.earlier;first exact Last. apply P.here.
Qed.
(* Every local no-trap step is discharged internally. A violating historical
   trap window is returned as an actual causal branch, not a run restriction. *)
Theorem pending_owned_or_actual_trap q choices inputs initial k older edge_inputs states
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 F.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older edge_inputs states view tokens stores entry labels cache query output ->
 O.owned(V.view_state view)tokens entry \/
 actual_trap_ancestor q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
 (P.point_of view tokens stores entry labels cache query output).
Proof.
 move=>Initialize Along E. induction E as
 [initial_inputs edge_inputs states view First Prefix FirstHistory |
 k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 E IH Prefix NextHistory].
 - left. move=>Busy.
   have Inner:=DUTLSUInnerStateFrame.DUTLSUInnerStateFrame.first_edge_idle choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)edge_inputs states view First.
   rewrite Inner in Busy. discriminate Busy.
 - have Link:=P.link_next q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 E Prefix NextHistory.
   case IdleAfter:(is_zero(Store.acc 45243%num(A.lane_store v1))).
   + left. move=>Busy. rewrite IdleAfter in Busy. discriminate Busy.
   + have Before:O.owned(V.view_state v0)tokens entry \/
     actual_trap_ancestor q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(P.point_of v0 tokens stores entry labels cache query output).
     { destruct IH as[Owned|Trap];first by left.
       case IdleBefore:(is_zero(Store.acc 45243%num(A.lane_store v0))).
       - left. move=>Busy. rewrite IdleBefore in Busy. discriminate Busy.
       - right;exact Trap. }
     destruct Before as[Owned|Trap].
     * have[Flow Window]:=F.execution_preserves_flow q choices inputs initial k older i0 s0 v0 tokens stores entry labels cache query output Initialize Along E.
     have[NextOwned|Cause]:=EXMemoryPendingOwnerCausalStep.EXMemoryPendingOwnerCausalStep.advance_owned_or_local_trap
     q choices inputs initial k older i0 s0 v0 tokens stores entry labels cache query output i1 s1 v1 Initialize Along E Flow Owned.
       -- left;exact NextOwned.
       -- right. exists 0,(P.point_of v0 tokens stores entry labels cache query output),
       (P.point_of v1(T.advance_tokens k(A.lane_store v0)tokens)
       (EXFunctionHistory.EXFunctionHistory.record_issue k(A.lane_store v0)stores)
       (J.advance k(A.lane_store v0)tokens entry)
       (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(V.view_state v1))(J.advance k(A.lane_store v0)tokens entry)labels)
       (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(V.view_state v0)tokens cache)
       (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(V.view_state v0)tokens query)
       (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(V.view_state v0)query output)).
       split;first exact Link. split;first apply P.here. exact Cause.
     * right. exact(trap_ancestor_extend q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)_ _ Trap Link).
Qed.
Theorem normal_completion_request_owner_or_trap q choices inputs initial(p:P.point choices)owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 PF.actual_execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)p ->
 EXMemoryCompletionLocalSources.EXMemoryCompletionLocalSources.completion_phase(N.point_store p) ->T.ex_token(P.tokens choices p)=Some owner ->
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
 (id=owner \/actual_trap_ancestor q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)p).
Proof.
 move=>Initialize Along E Phase Slot.
 have[n[response[credit[captured[id[issue[Bound[Chain[Actual[Backend[Cache[Entry[CurrentEntry[Token[At[Origin[Fire OldCases]]]]]]]]]]]]]]]]]:=
 EXMemoryNormalCompletionOwnerCases.EXMemoryNormalCompletionOwnerCases.normal_completion_request_owner_cases
 q choices inputs initial p owner Initialize Along E Phase Slot.
 have Cases:O.owned(V.view_state(P.actual choices p))(P.tokens choices p)(P.entry choices p) \/
 actual_trap_ancestor q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)p.
 { destruct p as[k older edge_inputs states view tokens stores entry labels cache query output].
   exact(pending_owned_or_actual_trap q choices inputs initial k older edge_inputs states view tokens stores entry labels cache query output Initialize Along E). }
 exists n,response,credit,captured,id,issue.
 split;first exact Bound. split;first exact Chain. split;first exact Actual. split;first exact Backend.
 split;first exact Cache. split;first exact Entry. split;first exact CurrentEntry. split;first exact Token.
 split;first exact At. split;first exact Origin. split;first exact Fire.
 destruct Cases as[Owned|Trap];last by right.
 have Busy:is_zero(Store.acc 45243%num(N.point_store p))=false.
 { destruct Phase as[[Word Response]|Word];rewrite Word;reflexivity. }
 have[e[actual_id[ActualEntry[ActualToken[ActualEX WB]]]]]:=Owned Busy.
 rewrite CurrentEntry in ActualEntry. injection ActualEntry as Same. subst e.
 rewrite Token in ActualToken. injection ActualToken as Same. subst actual_id.
 rewrite Slot in ActualEX. injection ActualEX as Same. left;symmetry;exact Same.
Qed.
Print Assumptions pending_owned_or_actual_trap.
Print Assumptions normal_completion_request_owner_or_trap.
End EXMemoryPendingOwnerCausalHistory.
