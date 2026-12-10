From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchAcceptedCacheCapture CacheIdleNoCaptureSpan IBFWaitingFirstConsumer EXMemoryReportExecutionAncestorFacts.
Module IMCacheFirstAcceptedInterval.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module H:=IMFetchAcceptedQueueHistory.IMFetchAcceptedQueueHistory.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Module K:=CacheIdleNoCaptureSpan.CacheIdleNoCaptureSpan.
Definition acceptedb(store:Store.t):bool:=(Store.acc 46593%num store==[::true])&&(Store.acc 46719%num store==[::true]).
Lemma accepted_dec store:{H.accepted store}+{~H.accepted store}.
Proof.
 case Test:(acceptedb store).
 - left. move/andP:Test=>[/eqP Valid /eqP Ready]. exact(conj Valid Ready).
 - right. move=>[Valid Ready]. move:Test. by rewrite /acceptedb Valid Ready !eqxx.
Qed.
Inductive quiet choices initial whole:P.point choices->P.point choices->Prop:=
| same:forall current,quiet choices initial whole current current
| step:forall first before after records,
 quiet choices initial whole first before ->S.execution choices initial whole before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 ~H.accepted(A.lane_store(P.actual choices before)) ->quiet choices initial whole first after.
Lemma quiet_as_span choices reset_inputs initial whole first last:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 D.domain choices initial whole ->quiet choices initial whole first last ->K.span choices initial whole first last.
Proof.
 move=>Init Domain Quiet. induction Quiet as[current|first before after records Past IH Execution Link Unaccepted].
 - exact(K.stay choices initial whole current).
 - have Clear:is_zero(Store.acc 5630%num(A.lane_store(P.actual choices before)))=true.
   { case Active:(is_zero(Store.acc 5630%num(A.lane_store(P.actual choices before))));first reflexivity.
     exfalso. apply Unaccepted. exact(proj1(IMFetchAcceptedCacheCapture.IMFetchAcceptedCacheCapture.actual_capture_iff choices reset_inputs initial whole before records Init Domain Execution)Active). }
   exact(K.step choices initial whole first before after IH Link Clear).
Qed.
Theorem search choices initial whole first current:
 W.segment choices initial whole first current ->
 (quiet choices initial whole first current /\ ~H.accepted(A.lane_store(P.actual choices current))) \/
 exists pivot,quiet choices initial whole first pivot /\ W.segment choices initial whole pivot current /\ H.accepted(A.lane_store(P.actual choices pivot)).
Proof.
 move=>Path. induction Path as[current records Execution|first before after records Past IH Execution Link Eval].
 - destruct(accepted_dec(A.lane_store(P.actual choices current)))as[Accepted|Unaccepted].
   + right. exists current. exact(conj(same choices initial whole current)(conj(W.segment_here choices initial whole current records Execution)Accepted)).
   + left. exact(conj(same choices initial whole current)Unaccepted).
 - destruct IH as[[Quiet Unaccepted]|[pivot[Quiet[Suffix Accepted]]]].
   + have NextQuiet:=step choices initial whole first before after records Quiet Execution Link Unaccepted.
     destruct(accepted_dec(A.lane_store(P.actual choices after)))as[Accepted|NotAccepted].
     * right. exists after. split;first exact NextQuiet. split;last exact Accepted.
       eapply W.segment_here. exact(S.next choices initial whole before after records Execution Link Eval).
     * left. exact(conj NextQuiet NotAccepted).
   + right. exists pivot. split;first exact Quiet. split;last exact Accepted.
     exact(W.followed choices initial whole pivot before after records Suffix Execution Link Eval).
Qed.
Lemma segment_order choices initial whole first last:
 W.segment choices initial whole first last ->
 Nat.le(P.cycle choices first)(P.cycle choices last) /\
 (P.cycle choices first = P.cycle choices last ->first=last).
Proof.
 move=>Path. induction Path as[current records Execution|first before after records Past[Below Equal]Execution Link Eval].
 - split;[exact(Nat.le_refl _)|reflexivity].
 - have Cycle:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ Link.
   split;first by rewrite Cycle;lia.
   move=>Same. rewrite Cycle in Same. exfalso. lia.
Qed.
Theorem enqueue_requires_prior_accepted choices reset_inputs initial whole first current:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 D.domain choices initial whole ->W.segment choices initial whole first current ->
 Store.acc 5591%num(A.lane_store(P.actual choices first))=zeros 3 ->
 is_zero(Store.acc 48096%num(A.lane_store(P.actual choices current)))=false ->
 exists pivot,quiet choices initial whole first pivot /\ W.segment choices initial whole pivot current /\
 H.accepted(A.lane_store(P.actual choices pivot)) /\ Nat.lt(P.cycle choices pivot)(P.cycle choices current).
Proof.
 move=>Init Domain Path Idle Enqueue.
 have Found:=search choices initial whole first current Path.
 destruct Found as[[Quiet Unaccepted]|[pivot[Quiet[Suffix Accepted]]]].
 - have[_ Clear]:=K.idle_no_enqueue choices initial whole first current(quiet_as_span choices reset_inputs initial whole first current Init Domain Quiet)Idle.
   rewrite Enqueue in Clear. discriminate Clear.
 - have[Below Equal]:=segment_order choices initial whole pivot current Suffix.
   have Different:P.cycle choices pivot<>P.cycle choices current.
   { move=>Same. have Point:=Equal Same. subst pivot.
     have[_ Clear]:=K.idle_no_enqueue choices initial whole first current(quiet_as_span choices reset_inputs initial whole first current Init Domain Quiet)Idle.
     rewrite Enqueue in Clear. discriminate Clear. }
   exists pivot. split;first exact Quiet. split;first exact Suffix. split;first exact Accepted. lia.
Qed.
Print Assumptions enqueue_requires_prior_accepted.
End IMCacheFirstAcceptedInterval.
