From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchPhysicalTagFlow FetchRequestFIFOOrderMath FetchQueueTaggedFIFOClockStep.
Module IMFetchPhysicalRequestOrder.
Module F:=IMFetchPhysicalTagFlow.IMFetchPhysicalTagFlow.
Module M:=FetchRequestFIFOOrderMath.FetchRequestFIFOOrderMath.
Module G:=FetchQueueTaggedFIFO.FetchQueueTaggedFIFO.
Module Clock:=FetchQueueTaggedFIFOClockStep.FetchQueueTaggedFIFOClockStep.
Module J:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Module R:=FetchQueueRingAlgebra.FetchQueueRingAlgebra.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Definition queued choices(current:P.point choices)(q:J.queue):=
 G.ordered(to_nat(Store.acc 47263%num(A.lane_store(P.actual choices current))))
 (to_nat(Store.acc 47261%num(A.lane_store(P.actual choices current))))
 (~~is_zero(Store.acc 47259%num(A.lane_store(P.actual choices current))))q.
Lemma cache_some choices initial whole current cache relay q first:
 F.flow choices initial whole current cache relay q first ->
 is_zero(Store.acc 48096%num(A.lane_store(P.actual choices current)))=false ->exists id request,cache=Some(id,request).
Proof.
 move=>Flow Active. have[Joint _]:=F.facts _ _ _ _ _ _ _ _ Flow.
 destruct cache as[[id request]|];first by exists id,request.
 have[_[Empty _]]:=Joint.
 have Idle:=IMFetchNonemptyRequestTags.IMFetchNonemptyRequestTags.idle_current(P.actual choices current)(Empty Logic.eq_refl).
 have Clear:=FetchCacheResponseEnqueueClear.FetchCacheResponseEnqueueClear.idle_no_enqueue(P.actual choices current)Idle.
 rewrite Active in Clear. discriminate Clear.
Qed.
Lemma all_old_smaller choices reset_sample initial whole current cache relay q first id request head tail maybe:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->F.flow choices initial whole current cache relay q first ->
 is_zero(Store.acc 48096%num(A.lane_store(P.actual choices current)))=false ->cache=Some(id,request) ->
 List.Forall(fun old=>Nat.lt old id)(M.ids(G.ordered head tail maybe q)).
Proof.
 move=>Init Domain Flow Active Cache. apply M.all_ids. move=>row old Member Label.
 have[position Source]:=M.ordered_member _ _ _ _ _ Member.
 destruct row as[entry|];last discriminate Label.
 unfold M.request_id in Label.
 destruct(J.request_tag entry)as[[old_id old_request]|]eqn:Tag;last discriminate Label.
 inversion Label;subst old.
 exact(F.new_request_larger choices reset_sample initial whole current cache relay q first id request Init Domain Flow Active Cache position entry old_id old_request Source Tag).
Qed.
Theorem actual_order choices reset_sample initial whole current cache relay q first:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->F.flow choices initial whole current cache relay q first ->
 StronglySorted Nat.lt(M.ids(queued choices current q)).
Proof.
 move=>Init Domain Flow. induction Flow as[reset_inputs inputs states view Initialize Eval|before after cache relay q first records head0 enq0 reset0 Past IH Execution Link Bound Head Enq Reset Next].
 - rewrite /queued M.ids_empty. constructor.
 - have[Joint _]:=F.facts _ _ _ _ _ _ _ _ Past.
   have Queue:=proj1(proj1(proj1(proj1 Joint))).
   have Good:=proj1(proj2 Queue).
   have[head[tail[maybe[valid[ready[reset[flush Facts]]]]]]]:=Clock.actual_link_order choices initial whole before after(fun _=>True)q cache Link Good.
   destruct Facts as[HB[TB[HW[TW[FW[EnqWord[ResetWord[FlushWord[AH[AT[AF[HN[TN Order]]]]]]]]]]]]].
   have HeadSame:head0=head.
   { have Words:=Logic.eq_trans(Logic.eq_sym Head)HW.
     have Numbers:=f_equal to_nat Words.
     by rewrite(@to_nat_from_nat_bounded 2 head0 Bound)(@to_nat_from_nat_bounded 2 head HB)in Numbers. }
   have EnqSame:enq0=R.enqueue head tail maybe valid by rewrite Enq in EnqWord;injection EnqWord.
   have ResetSame:reset0=reset by rewrite Reset in ResetWord;injection ResetWord.
   subst head0 enq0 reset0.
   have Current:queued choices before q=G.ordered head tail maybe q.
   { rewrite /queued HW TW FW(@to_nat_from_nat_bounded 2 head HB)(@to_nat_from_nat_bounded 2 tail TB).
     by destruct maybe. }
   rewrite Current in IH.
   rewrite /queued Order.
   case Cancel:(reset||flush);first by constructor.
   case Enqueue:(R.enqueue head tail maybe valid).
   + have Active:is_zero(Store.acc 48096%num(A.lane_store(P.actual choices before)))=false by rewrite EnqWord Enqueue.
     have[id[request Cache]]:=cache_some _ _ _ _ _ _ _ _ Past Active.
     have Older:=all_old_smaller choices reset_sample initial whole before cache relay q first id request head tail maybe Init Domain Past Active Cache.
     case Dequeue:(R.dequeue head tail maybe ready).
     * apply M.append_sorted with(id:=id)(request:=request).
       -- exact(M.ids_behead_sorted _ IH).
       -- exact(M.ids_behead_forall _ _ Older).
       -- exact Cache.
     * apply M.append_sorted with(id:=id)(request:=request);[exact IH|exact Older|exact Cache].
   + rewrite cats0. case:(R.dequeue head tail maybe ready);last exact IH.
     exact(M.ids_behead_sorted _ IH).
Qed.
Theorem actual_prefix choices reset_sample initial whole current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists cache relay q first,F.flow choices initial whole current cache relay q first /\StronglySorted Nat.lt(M.ids(queued choices current q)).
Proof.
 move=>Init Domain Execution. have[cache[relay[q[first Flow]]]]:=F.actual_prefix choices reset_sample initial whole current records Init Domain Execution.
 exists cache,relay,q,first. exact(conj Flow(actual_order choices reset_sample initial whole current cache relay q first Init Domain Flow)).
Qed.
Print Assumptions actual_prefix.
End IMFetchPhysicalRequestOrder.
