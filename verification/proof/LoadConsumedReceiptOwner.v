From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require EXMemoryRecordedOwnerLifecycle LoadDepartedBirthTimestamp LoadSynchronizedHeadWBMerge.
From NutProof Require ReferenceRFActiveEffect.
Module LoadConsumedReceiptOwner.



















Definition store {choices}(point:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.


(* A successful receipt may consume at its birth or after actual partial
   latency. This boundary records real progress and cancellation only. *)
Definition pending_consumed_receipt choices inputs initial(current:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)captured:Prop:=
 forall owner,NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->
 ~NutProof.EXMemoryRecordedOwnerLifecycle.EXMemoryRecordedOwnerLifecycle.seen_checker NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)owner current /\
 ~NutProof.EXMemoryRecordedOwnerLifecycle.EXMemoryRecordedOwnerLifecycle.cancelled NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)owner current /\
 exists before response consumed next waited rest,
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices response=Some captured /\
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices response)))=true /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)waited response consumed /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)consumed next /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)rest next current /\
 is_zero(Store.acc 8256%num(store consumed))=false.

Lemma consume_old_ex_absent k values tokens owner:
 Nat.lt owner k ->is_zero(Store.acc 8256%num values)=false ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k values tokens)<>Some owner.
Proof.
 move=>Bound Consume. unfold NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens;cbn[NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token].
 case:(is_zero(Store.acc 1297%num values));last discriminate.
 case:(is_zero(Store.acc 8381%num values));last discriminate.
 case:(is_zero(Store.acc 8324%num values)).
 - rewrite Consume. discriminate.
 - move=>Equal. injection Equal as Same. subst owner. lia.
Qed.
Lemma ancestor_ex_absent q choices initial whole n first last owner:
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.ancestor q choices initial whole n first last ->Nat.lt owner(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices first) ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices first)<>Some owner ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices last)<>Some owner.
Proof.
 move=>Path. induction Path as[first|n first middle last Link Path IH];first by move=>_ Absent.
 move=>Bound Absent.
 have[NextBound[NextEX NextWB]]:=NutProof.LoadDepartedBirthTimestamp.LoadDepartedBirthTimestamp.link_old_absent q choices initial whole first middle owner Link Bound Absent.
 exact(IH NextBound NextEX).
Qed.
Theorem recorded_receipt_is_wb choices inputs initial current captured owner issue:
 NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.actual_execution NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue ->NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->
 pending_consumed_receipt choices inputs initial current captured ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner.
Proof.
 move=>Execution Recorded Token Boundary.
 have[Unseen[Uncancelled[before[response[consumed[next[waited[rest[Born[Entry[Accepted[Wait[Link[Path Consume]]]]]]]]]]]]]]:=Boundary owner Token.
 have Bound:=NutProof.LoadDepartedBirthTimestamp.LoadDepartedBirthTimestamp.captured_owner_older_incoming NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response captured owner Born Entry Token.
 have Cycle:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born.
 have ResponseBound:Nat.lt owner(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices response)by lia.
 have ConsumedBound:Nat.lt owner(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices consumed).
 { have WaitCycle:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.ancestor_cycle NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)waited response consumed Wait. lia. }
 have NextBound:Nat.lt owner(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices next).
 { have CNext:=NutProof.EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)consumed next Link. lia. }
 have NextEX:NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices next)<>Some owner.
 { rewrite(NutProof.LoadSynchronizedHeadWBMerge.LoadSynchronizedHeadWBMerge.link_tokens NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)consumed next Link).
   exact(consume_old_ex_absent(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices consumed)(store consumed)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices consumed)owner ConsumedBound Consume). }
 have Absent:=ancestor_ex_absent NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)rest next current owner Path NextBound NextEX.
 have Cases:=NutProof.EXMemoryRecordedOwnerLifecycle.EXMemoryRecordedOwnerLifecycle.recorded_owner_present_seen_or_cancelled NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)
  Execution owner issue Recorded.
 have Eta:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)
  (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)=current.
 { destruct current;reflexivity. }
 rewrite Eta in Cases.
 destruct Cases as[[EX|[WB|Checker]]|[Seen|Cancelled]].
 - exact(False_ind _ (Absent EX)).
 - exact WB.
 - exfalso. apply Unseen. exists 0,current. split;first exact Execution. split;[exact(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.here NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current)|exact Checker].
 - exact(False_ind _ (Unseen Seen)).
 - exact(False_ind _ (Uncancelled Cancelled)).
Qed.
Print Assumptions recorded_receipt_is_wb.
End LoadConsumedReceiptOwner.
