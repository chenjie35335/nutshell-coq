From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require LoadLDConditionalLocalStep EXMemoryRecordedOwnerLifecycle LoadDepartedBirthTimestamp LoadSynchronizedHeadWBMerge.
Module LoadConsumedReceiptOwner.
Module Step:=LoadLDConditionalLocalStep.LoadLDConditionalLocalStep.
Module Life:=EXMemoryRecordedOwnerLifecycle.EXMemoryRecordedOwnerLifecycle.
Module Age:=LoadDepartedBirthTimestamp.LoadDepartedBirthTimestamp.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module Merge:=LoadSynchronizedHeadWBMerge.LoadSynchronizedHeadWBMerge.
Module N:=LoadLDConditionalNormalCompletion.LoadLDConditionalNormalCompletion.
Module Old:=LoadSynchronizedLDLocalStep.LoadSynchronizedLDLocalStep.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module H:=LoadDataReceiptHistory.LoadDataReceiptHistory.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module L:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module DM:=DUTRFSharedMetadata.DUTRFSharedMetadata.
Module RM:=ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.
Module RB:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.
Module Comp:=LoadRFWriteCompatibility.LoadRFWriteCompatibility.
Module Math:=MisaRFWriteCompatibility.MisaRFWriteCompatibility.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Module Shape:=ReferenceLDDataShape.ReferenceLDDataShape.
Definition store {choices}(point:P.point choices):=A.lane_store(P.actual choices point).
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.


(* A successful receipt may consume at its birth or after actual partial
   latency. This boundary records real progress and cancellation only. *)
Definition pending_consumed_receipt choices inputs initial(current:P.point choices)captured:Prop:=
 forall owner,J.capture_token captured=Some owner ->
 ~Life.seen_checker Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)owner current /\
 ~Life.cancelled Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)owner current /\
 exists before response consumed next waited rest,
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response /\
 P.entry choices response=Some captured /\
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of Q.LoadQueue(V.view_state(P.actual choices response)))=true /\
 P.ancestor Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)waited response consumed /\
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)consumed next /\
 P.ancestor Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)rest next current /\
 is_zero(Store.acc 8256%num(store consumed))=false.

Lemma consume_old_ex_absent k values tokens owner:
 Nat.lt owner k ->is_zero(Store.acc 8256%num values)=false ->
 T.ex_token(T.advance_tokens k values tokens)<>Some owner.
Proof.
 move=>Bound Consume. unfold T.advance_tokens;cbn[T.ex_token].
 case:(is_zero(Store.acc 1297%num values));last discriminate.
 case:(is_zero(Store.acc 8381%num values));last discriminate.
 case:(is_zero(Store.acc 8324%num values)).
 - rewrite Consume. discriminate.
 - move=>Equal. injection Equal as Same. subst owner. lia.
Qed.
Lemma ancestor_ex_absent q choices initial whole n first last owner:
 P.ancestor q choices initial whole n first last ->Nat.lt owner(P.cycle choices first) ->
 T.ex_token(P.tokens choices first)<>Some owner ->T.ex_token(P.tokens choices last)<>Some owner.
Proof.
 move=>Path. induction Path as[first|n first middle last Link Path IH];first by move=>_ Absent.
 move=>Bound Absent.
 have[NextBound[NextEX NextWB]]:=Age.link_old_absent q choices initial whole first middle owner Link Bound Absent.
 exact(IH NextBound NextEX).
Qed.
Theorem recorded_receipt_is_wb choices inputs initial current captured owner issue:
 PF.actual_execution Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current ->
 P.stores choices current owner=Some issue ->J.capture_token captured=Some owner ->
 pending_consumed_receipt choices inputs initial current captured ->
 T.wb_token(P.tokens choices current)=Some owner.
Proof.
 move=>Execution Recorded Token Boundary.
 have[Unseen[Uncancelled[before[response[consumed[next[waited[rest[Born[Entry[Accepted[Wait[Link[Path Consume]]]]]]]]]]]]]]:=Boundary owner Token.
 have Bound:=Age.captured_owner_older_incoming Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response captured owner Born Entry Token.
 have Cycle:=PF.link_cycle Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before response Born.
 have ResponseBound:Nat.lt owner(P.cycle choices response)by lia.
 have ConsumedBound:Nat.lt owner(P.cycle choices consumed).
 { have WaitCycle:=PF.ancestor_cycle Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)waited response consumed Wait. lia. }
 have NextBound:Nat.lt owner(P.cycle choices next).
 { have CNext:=PF.link_cycle Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)consumed next Link. lia. }
 have NextEX:T.ex_token(P.tokens choices next)<>Some owner.
 { rewrite(Merge.link_tokens Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)consumed next Link).
   exact(consume_old_ex_absent(P.cycle choices consumed)(store consumed)(P.tokens choices consumed)owner ConsumedBound Consume). }
 have Absent:=ancestor_ex_absent Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)rest next current owner Path NextBound NextEX.
 have Cases:=Life.recorded_owner_present_seen_or_cancelled Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  (P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)(P.actual choices current)
  (P.tokens choices current)(P.stores choices current)(P.entry choices current)(P.labels choices current)(P.cache choices current)(P.query choices current)(P.output choices current)
  Execution owner issue Recorded.
 have Eta:P.point_of(P.actual choices current)(P.tokens choices current)(P.stores choices current)
  (P.entry choices current)(P.labels choices current)(P.cache choices current)(P.query choices current)(P.output choices current)=current.
 { destruct current;reflexivity. }
 rewrite Eta in Cases.
 destruct Cases as[[EX|[WB|Checker]]|[Seen|Cancelled]].
 - exact(False_ind _ (Absent EX)).
 - exact WB.
 - exfalso. apply Unseen. exists 0,current. split;first exact Execution. split;[exact(P.here Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current)|exact Checker].
 - exact(False_ind _ (Unseen Seen)).
 - exact(False_ind _ (Uncancelled Cancelled)).
Qed.
Print Assumptions recorded_receipt_is_wb.
End LoadConsumedReceiptOwner.
