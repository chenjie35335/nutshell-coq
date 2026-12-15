From NutProof Require IMCNoExceptionExecutionDomain.
From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MemoryOriginalPrefixStoreUnique IMCNoExceptionMemoryTrapSupports EXMemoryReportExecutionAncestorFacts EXMemoryPendingOwnerEpochTrap EXIssueSurvivalWindow LoadDepartedBirthTimestamp LoadSynchronizedReceiptCompletion CompressedLoadSynchronizedWordEffects PipelineResetCoherence.
Module IMCCompressedLoadObservationControl.




















Definition store {choices}(point:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point).
Lemma reached q choices initial whole point:EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.actual_execution q choices initial whole point ->DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices point)(store point).
Proof.
 move=>Execution.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace q choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices point)Execution.
 exact(EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached q choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices point)History(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point))(ActualFlatEdgeView.ActualFlatEdgeView.view_root(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point))).
Qed.
Lemma same_cycle_store q choices initial whole left right:
 EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.actual_execution q choices initial whole left ->EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.actual_execution q choices initial whole right ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices left= EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices right ->store left=store right.
Proof.
 move=>Left Right Cycle.
 have L:=reached q choices initial whole left Left.
 have RR:=reached q choices initial whole right Right.
 have R0:DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices left)(store right).
 { rewrite Cycle. exact RR. }
 exact(MemoryOriginalPrefixStoreUnique.MemoryOriginalPrefixStoreUnique.reached_store choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices left)(store left)(store right)L R0).
Qed.
Lemma link_present_back q choices initial whole before after owner:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole before after ->owner<>EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before ->EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices after) ->EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices before) /\is_zero(Store.acc 1297%num(store before))=true.
Proof.
 move=>Link Different Present.
 destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix History].
 cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual store]in Different,Present|-*.
 have[_ Reset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0 v0.
 exact(EXIssueSurvivalWindow.EXIssueSurvivalWindow.past_present k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens owner Reset Different Present).
Qed.
Theorem ancestor_present_back q choices initial whole n first last owner:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole n first last ->Nat.lt owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices first) ->EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices last) ->EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices first).
Proof.
 move=>Path. induction Path as[point|n first middle last Link Tail IH];move=>Bound Present;first exact Present.
 have Cycle:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle q choices initial whole first middle Link.
 have NextBound:Nat.lt owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices middle)by lia.
 have Previous:=IH NextBound Present.
 exact(proj1(link_present_back q choices initial whole first middle owner Link ltac:(lia)Previous)).
Qed.
Theorem ancestor_start_reset q choices initial whole n first last owner:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole n first last ->n<>0 ->Nat.lt owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices first) ->EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices last) ->is_zero(Store.acc 1297%num(store first))=true.
Proof.
 move=>Path. destruct Path as[point|n first middle last Link Tail];move=>Positive Bound Present.
 - exfalso. apply Positive. reflexivity.
 - have Cycle:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle q choices initial whole first middle Link.
   have NextBound:Nat.lt owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices middle)by lia.
   have Previous:=ancestor_present_back q choices initial whole n middle last owner Tail NextBound Present.
   exact(proj2(link_present_back q choices initial whole first middle owner Link ltac:(lia)Previous)).
Qed.
Theorem no_epoch_trap q choices inputs initial finish:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->~EXMemoryPendingOwnerEpochTrap.EXMemoryPendingOwnerEpochTrap.current_epoch_trap q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)finish.
Proof.
 move=>Initialize Domain[n[source[next[Link[Chain[Owned[Raised[Window Reset]]]]]]]].
 have Reach:=reached q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)source(EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_left_execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)source next Link).
 have Clear:=IMCNoExceptionMemoryTrapSupports.IMCNoExceptionMemoryTrapSupports.memory_no_trap choices inputs initial Initialize Domain(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices source)(store source)Reach Window Reset.
 rewrite Clear in Raised. discriminate Raised.
Qed.
(* Both endpoint resets are physical observation facts, not a global reset
   restriction. An old live owner propagates reset-clear BACK through its
   actual ancestor path; arbitrary equal-time outgoing views are joined only
   through the same original input-prefix store identity. *)
Theorem actual_control choices inputs initial current after captured owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->IMCNoExceptionExecutionDomain.IMCNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current after ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner ->
 is_zero(Store.acc 1297%num(store current))=true ->is_zero(Store.acc 1297%num(store after))=true ->
 CompressedLoadSynchronizedWordEffects.CompressedLoadSynchronizedWordEffects.observation_control choices inputs initial current captured.
Proof.
 move=>Initialize Domain Last Token WB CurrentReset AfterReset before response steps Born Path Normal Accepted Entry.
 split;first exact(no_epoch_trap MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial response Initialize Domain).
 move=>slot SlotLink.
 have SlotActual:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_right_execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot SlotLink.
 have SlotReach:=reached MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)slot SlotActual.
 have ResetSlot:is_zero(Store.acc 1297%num(store slot))=true.
 { have Cases:=LoadSynchronizedReceiptCompletion.LoadSynchronizedReceiptCompletion.birth_outgoing MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current Path.
   destruct Cases as[[Zero Same]|[next[rest[Count[First Tail]]]]].
   - subst response.
     have LC:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current slot SlotLink.
     have RC:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current after Last.
     have Values:=same_cycle_store MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)slot after SlotActual(EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_right_execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current after Last)ltac:(by rewrite LC RC).
     by rewrite Values.
   - have Age0:=LoadDepartedBirthTimestamp.LoadDepartedBirthTimestamp.captured_owner_older_incoming MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response captured owner Born Entry Token.
     have BC:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born.
     have NC:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next First.
     have Bound:Nat.lt owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices next)by lia.
     have Present:EXIssueSurvivalWindow.EXIssueSurvivalWindow.present owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)by right;left;exact WB.
     have NextReset:is_zero(Store.acc 1297%num(store next))=true.
     { destruct rest as[|rest].
       + have Cycle:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.ancestor_cycle MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)0 next current Tail.
         have Values:=same_cycle_store MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)next current(EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_right_execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next First)(EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_left_execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current after Last)ltac:(lia).
         by rewrite Values.
       + exact(ancestor_start_reset MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)rest.+1 next current owner Tail ltac:(discriminate)Bound Present). }
     have SC:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot SlotLink.
     have Values:=same_cycle_store MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)slot next SlotActual(EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_right_execution MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next First)ltac:(by rewrite SC NC).
     by rewrite Values.
 }
 split;last exact ResetSlot.
 exact(IMCNoExceptionMemoryTrapSupports.IMCNoExceptionMemoryTrapSupports.reached_trap_clear choices inputs initial(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices slot)(store slot)Initialize Domain SlotReach ResetSlot).
Qed.

End IMCCompressedLoadObservationControl.
