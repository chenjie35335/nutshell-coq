From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCFetchAcceptedCacheCapture CacheIdleNoCaptureSpan IBFWaitingFirstConsumer EXMemoryReportExecutionAncestorFacts.
Module IMCCacheFirstAcceptedInterval.
Definition acceptedb(store:Store.t):bool:=(Store.acc 46593%num store==[::true])&&(Store.acc 46719%num store==[::true]).
Lemma accepted_dec store:{IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.accepted store}+{~IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.accepted store}.
Proof.
 case Test:(acceptedb store).
 - left. move/andP:Test=>[/eqP Valid /eqP Ready]. exact(conj Valid Ready).
 - right. move=>[Valid Ready]. move:Test. by rewrite /acceptedb Valid Ready !eqxx.
Qed.
Inductive quiet choices initial whole:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->Prop:=
| same:forall current,quiet choices initial whole current current
| step:forall first before after records,
 quiet choices initial whole first before ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 ~IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.accepted(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)) ->quiet choices initial whole first after.
Lemma quiet_as_span choices reset_inputs initial whole first last:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->quiet choices initial whole first last ->CacheIdleNoCaptureSpan.CacheIdleNoCaptureSpan.span choices initial whole first last.
Proof.
 move=>Init Domain Quiet. induction Quiet as[current|first before after records Past IH Execution Link Unaccepted].
 - exact(CacheIdleNoCaptureSpan.CacheIdleNoCaptureSpan.stay choices initial whole current).
 - have Clear:is_zero(Store.acc 5630%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
   { case Active:(is_zero(Store.acc 5630%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))));first reflexivity.
     exfalso. apply Unaccepted. exact(proj1(IMCFetchAcceptedCacheCapture.IMCFetchAcceptedCacheCapture.actual_capture_iff choices reset_inputs initial whole before records Init Domain Execution)Active). }
   exact(CacheIdleNoCaptureSpan.CacheIdleNoCaptureSpan.step choices initial whole first before after IH Link Clear).
Qed.
Theorem search choices initial whole first current:
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole first current ->
 (quiet choices initial whole first current /\ ~IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.accepted(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))) \/
 exists pivot,quiet choices initial whole first pivot /\ IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole pivot current /\ IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.accepted(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot)).
Proof.
 move=>Path. induction Path as[current records Execution|first before after records Past IH Execution Link Eval].
 - destruct(accepted_dec(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))as[Accepted|Unaccepted].
   + right. exists current. exact(conj(same choices initial whole current)(conj(IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment_here choices initial whole current records Execution)Accepted)).
   + left. exact(conj(same choices initial whole current)Unaccepted).
 - destruct IH as[[Quiet Unaccepted]|[pivot[Quiet[Suffix Accepted]]]].
   + have NextQuiet:=step choices initial whole first before after records Quiet Execution Link Unaccepted.
     destruct(accepted_dec(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))as[Accepted|NotAccepted].
     * right. exists after. split;first exact NextQuiet. split;last exact Accepted.
       eapply IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment_here. exact(LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial whole before after records Execution Link Eval).
     * left. exact(conj NextQuiet NotAccepted).
   + right. exists pivot. split;first exact Quiet. split;last exact Accepted.
     exact(IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.followed choices initial whole pivot before after records Suffix Execution Link Eval).
Qed.
Lemma segment_order choices initial whole first last:
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole first last ->
 Nat.le(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices first)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices last) /\
 (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices first = EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices last ->first=last).
Proof.
 move=>Path. induction Path as[current records Execution|first before after records Past[Below Equal]Execution Link Eval].
 - split;[exact(Nat.le_refl _)|reflexivity].
 - have Cycle:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ Link.
   split;first by rewrite Cycle;lia.
   move=>Same. rewrite Cycle in Same. exfalso. lia.
Qed.
Theorem enqueue_requires_prior_accepted choices reset_inputs initial whole first current:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole first current ->
 Store.acc 5591%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices first))=zeros 3 ->
 is_zero(Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 exists pivot,quiet choices initial whole first pivot /\ IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole pivot current /\
 IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.accepted(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices pivot)) /\ Nat.lt(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices pivot)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).
Proof.
 move=>Init Domain Path Idle Enqueue.
 have Found:=search choices initial whole first current Path.
 destruct Found as[[Quiet Unaccepted]|[pivot[Quiet[Suffix Accepted]]]].
 - have[_ Clear]:=CacheIdleNoCaptureSpan.CacheIdleNoCaptureSpan.idle_no_enqueue choices initial whole first current(quiet_as_span choices reset_inputs initial whole first current Init Domain Quiet)Idle.
   rewrite Enqueue in Clear. discriminate Clear.
 - have[Below Equal]:=segment_order choices initial whole pivot current Suffix.
   have Different:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices pivot<>EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current.
   { move=>Same. have Point:=Equal Same. subst pivot.
     have[_ Clear]:=CacheIdleNoCaptureSpan.CacheIdleNoCaptureSpan.idle_no_enqueue choices initial whole first current(quiet_as_span choices reset_inputs initial whole first current Init Domain Quiet)Idle.
     rewrite Enqueue in Clear. discriminate Clear. }
   exists pivot. split;first exact Quiet. split;first exact Suffix. split;first exact Accepted. lia.
Qed.
Print Assumptions enqueue_requires_prior_accepted.
End IMCCacheFirstAcceptedInterval.
