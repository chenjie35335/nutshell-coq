From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchPhysicalTagFlow IMFetchQuietPCSuccessor.
Module IMFetchLastAcceptedSuccessor.
Module F:=IMFetchPhysicalTagFlow.IMFetchPhysicalTagFlow.
Module H:=IMFetchQuietPCSuccessor.IMFetchQuietPCSuccessor.
Module I:=IMCacheFirstAcceptedInterval.IMCacheFirstAcceptedInterval.
Module K:=IMFetchResponseRequestTagOrder.IMFetchResponseRequestTagOrder.
Module T:=FetchRequestTagHistory.FetchRequestTagHistory.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Theorem last_accepted_interval choices reset_sample initial whole current cache relay q first:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->F.flow choices initial whole current cache relay q first ->
 forall id request,cache=Some(id,request) ->
 exists accepted successor records,
 S.execution choices initial whole accepted records /\P.cycle choices accepted=id /\
 A.lane_store(P.actual choices accepted)=request /\
 IMFetchAcceptedQueueHistory.IMFetchAcceptedQueueHistory.accepted request /\
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole accepted successor /\
 K.span choices initial whole successor(Some(id,request))current cache.
Proof.
 move=>Init Domain Flow. induction Flow as[reset_inputs inputs states view Initialize Eval|before after cache relay q first records head enq reset Past IH Execution Link Bound Head Enq Reset Next];move=>id request At.
 - discriminate At.
 - have Direct:=IMFetchRequestDirect.IMFetchRequestDirect.actual_direct choices reset_sample initial whole Init Domain before records Execution.
   unfold T.next_cache in At.
   case Capture:(is_zero(Store.acc 5630%num(A.lane_store(P.actual choices before))))in At.
   + have[accepted[successor[oldrecords[Run[Cycle[Store[Accepted[OldLink Suffix]]]]]]]]:=IH id request At.
     exists accepted,successor,oldrecords. split;first exact Run. split;first exact Cycle.
     split;first exact Store. split;first exact Accepted. split;first exact OldLink.
     exact(K.step choices initial whole successor(Some(id,request))before cache after records relay Suffix Execution Link).
   + unfold T.selected in At. rewrite Direct in At. inversion At;subst id request.
     exists before,after,records. split;first exact Execution. split;first reflexivity.
     split;first reflexivity. split.
     * exact(proj1(IMFetchAcceptedCacheCapture.IMFetchAcceptedCacheCapture.actual_capture_iff choices reset_sample initial whole before records Init Domain Execution)Capture).
     * split;first exact Link. rewrite /T.next_cache Capture /T.selected Direct.
       exact(K.same choices initial whole after _).
Qed.
Theorem actual_quiet_successor choices reset_sample initial whole current cache relay q first id request:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->F.flow choices initial whole current cache relay q first ->cache=Some(id,request) ->
 exists accepted successor records,
 S.execution choices initial whole accepted records /\P.cycle choices accepted=id /\
 A.lane_store(P.actual choices accepted)=request /\
 IMFetchAcceptedQueueHistory.IMFetchAcceptedQueueHistory.accepted request /\
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole accepted successor /\
 I.quiet choices initial whole successor current.
Proof.
 move=>Init Domain Flow At.
 have[accepted[successor[records[Run[Cycle[Store[Accepted[Link Suffix]]]]]]]]:=last_accepted_interval choices reset_sample initial whole current cache relay q first Init Domain Flow id request At.
 exists accepted,successor,records. split;first exact Run. split;first exact Cycle.
 split;first exact Store. split;first exact Accepted. split;first exact Link.
 have NextCycle:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_cycle _ _ _ _ _ _ Link.
 have Later:Nat.lt id(P.cycle choices successor)by rewrite NextCycle Cycle;lia.
 exact(K.old_final_tag_quiet choices reset_sample initial whole successor(Some(id,request))current cache id Init Domain Suffix Later id request At(Nat.le_refl _)).
Qed.
Theorem actual_pc_or_recovery choices reset_sample initial whole current cache relay q first id request:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->F.flow choices initial whole current cache relay q first ->cache=Some(id,request) ->
 H.recovery request \/
 H.pc choices current=FetchAcceptedPNPCSuccessor.FetchAcceptedPNPCSuccessor.npc(Store.acc 192%num request) \/
 exists accepted successor edge after records,
 P.cycle choices accepted=id /\A.lane_store(P.actual choices accepted)=request /\
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole accepted successor /\
 I.quiet choices initial whole successor edge /\S.execution choices initial whole edge records /\
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole edge after /\
 I.quiet choices initial whole after current /\H.recovery(A.lane_store(P.actual choices edge)).
Proof.
 move=>Init Domain Flow At.
 have[accepted[successor[oldrecords[Run[Cycle[Store[Accepted[Link Quiet]]]]]]]]:=actual_quiet_successor choices reset_sample initial whole current cache relay q first id request Init Domain Flow At.
 have AcceptedActual:IMFetchAcceptedQueueHistory.IMFetchAcceptedQueueHistory.accepted(A.lane_store(P.actual choices accepted))by rewrite Store.
 have Cases:=H.accepted_successor_or_recovery choices initial whole accepted successor current Link AcceptedActual Quiet.
 rewrite Store in Cases. destruct Cases as[Recovery|Cases].
 - by left.
 - destruct Cases as[Value|Cases].
   + by right;left.
   + destruct Cases as[edge[after[records[Prefix[Past[Step[Suffix Cause]]]]]]].
     right;right. exists accepted,successor,edge,after,records.
     exact(conj Cycle(conj Store(conj Link(conj Prefix(conj Past(conj Step(conj Suffix Cause))))))).
Qed.
Print Assumptions actual_pc_or_recovery.
End IMFetchLastAcceptedSuccessor.
