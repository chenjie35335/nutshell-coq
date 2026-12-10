From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MemoryOriginalPrefixStoreUnique IMNoExceptionMemoryTrapSupports EXMemoryReportExecutionAncestorFacts EXMemoryPendingOwnerEpochTrap EXIssueSurvivalWindow LoadDepartedBirthTimestamp LoadSynchronizedReceiptCompletion LoadSynchronizedNarrowEffects PipelineResetCoherence.
Module IMNoExceptionLoadObservationControl.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module Trace:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.
Module MR:=DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module Trap:=IMNoExceptionMemoryTrapSupports.IMNoExceptionMemoryTrapSupports.
Module Epoch:=EXMemoryPendingOwnerEpochTrap.EXMemoryPendingOwnerEpochTrap.
Module Back:=EXIssueSurvivalWindow.EXIssueSurvivalWindow.
Module Birth:=LoadSynchronizedReceiptCompletion.LoadSynchronizedReceiptCompletion.
Module Age:=LoadDepartedBirthTimestamp.LoadDepartedBirthTimestamp.
Module Effects:=LoadSynchronizedNarrowEffects.LoadSynchronizedNarrowEffects.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Definition store {choices}(point:P.point choices):=A.lane_store(P.actual choices point).
Lemma reached q choices initial whole point:PF.actual_execution q choices initial whole point ->MR.reached choices initial whole(P.cycle choices point)(store point).
Proof.
 move=>Execution.
 have History:=EF.projects_trace q choices initial whole(P.cycle choices point)(P.previous choices point)(P.inputs choices point)(P.states choices point)(P.actual choices point)(P.tokens choices point)(P.stores choices point)(P.entry choices point)(P.labels choices point)(P.cache choices point)(P.query choices point)(P.output choices point)Execution.
 exact(Trace.current_reached q choices initial whole(P.cycle choices point)(P.states choices point)(P.tokens choices point)(P.stores choices point)(P.entry choices point)(P.labels choices point)(P.cache choices point)(P.query choices point)(P.output choices point)History(V.view_state(P.actual choices point))(V.view_root(P.actual choices point))).
Qed.
Lemma same_cycle_store q choices initial whole left right:
 PF.actual_execution q choices initial whole left ->PF.actual_execution q choices initial whole right ->P.cycle choices left= P.cycle choices right ->store left=store right.
Proof.
 move=>Left Right Cycle.
 have L:=reached q choices initial whole left Left.
 have RR:=reached q choices initial whole right Right.
 have R0:MR.reached choices initial whole(P.cycle choices left)(store right).
 { rewrite Cycle. exact RR. }
 exact(MemoryOriginalPrefixStoreUnique.MemoryOriginalPrefixStoreUnique.reached_store choices initial whole(P.cycle choices left)(store left)(store right)L R0).
Qed.
Lemma link_present_back q choices initial whole before after owner:
 P.link q choices initial whole before after ->owner<>P.cycle choices before ->Back.present owner(P.tokens choices after) ->Back.present owner(P.tokens choices before) /\is_zero(Store.acc 1297%num(store before))=true.
Proof.
 move=>Link Different Present.
 destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix History].
 cbn[P.point_of P.cycle P.tokens P.actual store]in Different,Present|-*.
 have[_ Reset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(F.Cycle k)older i0 s0 v0.
 exact(Back.past_present k(A.lane_store v0)tokens owner Reset Different Present).
Qed.
Theorem ancestor_present_back q choices initial whole n first last owner:
 P.ancestor q choices initial whole n first last ->Nat.lt owner(P.cycle choices first) ->Back.present owner(P.tokens choices last) ->Back.present owner(P.tokens choices first).
Proof.
 move=>Path. induction Path as[point|n first middle last Link Tail IH];move=>Bound Present;first exact Present.
 have Cycle:=PF.link_cycle q choices initial whole first middle Link.
 have NextBound:Nat.lt owner(P.cycle choices middle)by lia.
 have Previous:=IH NextBound Present.
 exact(proj1(link_present_back q choices initial whole first middle owner Link ltac:(lia)Previous)).
Qed.
Theorem ancestor_start_reset q choices initial whole n first last owner:
 P.ancestor q choices initial whole n first last ->n<>0 ->Nat.lt owner(P.cycle choices first) ->Back.present owner(P.tokens choices last) ->is_zero(Store.acc 1297%num(store first))=true.
Proof.
 move=>Path. destruct Path as[point|n first middle last Link Tail];move=>Positive Bound Present.
 - exfalso. apply Positive. reflexivity.
 - have Cycle:=PF.link_cycle q choices initial whole first middle Link.
   have NextBound:Nat.lt owner(P.cycle choices middle)by lia.
   have Previous:=ancestor_present_back q choices initial whole n middle last owner Tail NextBound Present.
   exact(proj2(link_present_back q choices initial whole first middle owner Link ltac:(lia)Previous)).
Qed.
Theorem no_epoch_trap q choices inputs initial finish:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->~Epoch.current_epoch_trap q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)finish.
Proof.
 move=>Initialize Domain[n[source[next[Link[Chain[Owned[Raised[Window Reset]]]]]]]].
 have Reach:=reached q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)source(PF.link_left_execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)source next Link).
 have Clear:=Trap.memory_no_trap choices inputs initial Initialize Domain(P.cycle choices source)(store source)Reach Window Reset.
 rewrite Clear in Raised. discriminate Raised.
Qed.
(* Both endpoint resets are physical observation facts, not a global reset
   restriction. An old live owner propagates reset-clear BACK through its
   actual ancestor path; arbitrary equal-time outgoing views are joined only
   through the same original input-prefix store identity. *)
Theorem actual_control choices inputs initial current after captured owner:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current after ->
 J.capture_token captured=Some owner ->T.wb_token(P.tokens choices current)=Some owner ->
 is_zero(Store.acc 1297%num(store current))=true ->is_zero(Store.acc 1297%num(store after))=true ->
 Effects.observation_control choices inputs initial current captured.
Proof.
 move=>Initialize Domain Last Token WB CurrentReset AfterReset before response steps Born Path Normal Accepted Entry.
 split;first exact(no_epoch_trap Q.LoadQueue choices inputs initial response Initialize Domain).
 move=>slot SlotLink.
 have SlotActual:=PF.link_right_execution Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot SlotLink.
 have SlotReach:=reached Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)slot SlotActual.
 have ResetSlot:is_zero(Store.acc 1297%num(store slot))=true.
 { have Cases:=Birth.birth_outgoing Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)steps response current Path.
   destruct Cases as[[Zero Same]|[next[rest[Count[First Tail]]]]].
   - subst response.
     have LC:=PF.link_cycle Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current slot SlotLink.
     have RC:=PF.link_cycle Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current after Last.
     have Values:=same_cycle_store Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)slot after SlotActual(PF.link_right_execution Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current after Last)ltac:(by rewrite LC RC).
     by rewrite Values.
   - have Age0:=Age.captured_owner_older_incoming Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response captured owner Born Entry Token.
     have BC:=PF.link_cycle Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born.
     have NC:=PF.link_cycle Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next First.
     have Bound:Nat.lt owner(P.cycle choices next)by lia.
     have Present:Back.present owner(P.tokens choices current)by right;left;exact WB.
     have NextReset:is_zero(Store.acc 1297%num(store next))=true.
     { destruct rest as[|rest].
       + have Cycle:=PF.ancestor_cycle Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)0 next current Tail.
         have Values:=same_cycle_store Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)next current(PF.link_right_execution Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next First)(PF.link_left_execution Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current after Last)ltac:(lia).
         by rewrite Values.
       + exact(ancestor_start_reset Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)rest.+1 next current owner Tail ltac:(discriminate)Bound Present). }
     have SC:=PF.link_cycle Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response slot SlotLink.
     have Values:=same_cycle_store Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)slot next SlotActual(PF.link_right_execution Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)response next First)ltac:(by rewrite SC NC).
     by rewrite Values.
 }
 split;last exact ResetSlot.
 exact(Trap.reached_trap_clear choices inputs initial(P.cycle choices slot)(store slot)Initialize Domain SlotReach ResetSlot).
Qed.
Print Assumptions actual_control.
End IMNoExceptionLoadObservationControl.
