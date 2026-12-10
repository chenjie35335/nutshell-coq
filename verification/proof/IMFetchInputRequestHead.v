From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchPhysicalRequestOrder FetchQueueTaggedInputHead FetchRequestTagPNPC FetchRequestUserOrigin FetchRequestNextPC.
Module IMFetchInputRequestHead.
Module O:=IMFetchPhysicalRequestOrder.IMFetchPhysicalRequestOrder.
Module F:=IMFetchPhysicalTagFlow.IMFetchPhysicalTagFlow.
Module M:=FetchRequestFIFOOrderMath.FetchRequestFIFOOrderMath.
Module J:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module H:=IMFetchAcceptedQueueHistory.IMFetchAcceptedQueueHistory.
Module T:=FetchRequestTagHistory.FetchRequestTagHistory.
Module C:=LoCircuit.LoCircuit.
Theorem actual_head choices reset_sample initial whole current cache relay q first:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->F.flow choices initial whole current cache relay q first ->
 is_zero(Store.acc 46570%num(A.lane_store(P.actual choices current)))=false ->
 exists entry rest id request,
 O.queued choices current q=Some entry::rest /\J.request_tag entry=Some(id,request) /\
 List.Forall(fun newer=>Nat.lt id newer)(M.ids rest) /\
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id request /\H.accepted request /\
 Store.acc 46566%num(A.lane_store(P.actual choices current))=C.fit(Fuint 39)(FetchRequestUserOrigin.FetchRequestUserOrigin.pc(T.value(Some(id,request)))) /\
 Store.acc 46564%num(A.lane_store(P.actual choices current))=FetchRequestNextPC.FetchRequestNextPC.next_pc(T.value(Some(id,request))).
Proof.
 move=>Init Domain Flow Valid.
 have[Joint _]:=F.facts _ _ _ _ _ _ _ _ Flow.
 have Physical:=proj1(proj1(proj1 Joint)).
 have[head[tail[maybe[entry[rest[HB[TB[HW[TW[FW[Nonempty[At[Order[Age[Witness[PC[NPC Word]]]]]]]]]]]]]]]]]:=FetchQueueTaggedInputHead.FetchQueueTaggedInputHead.actual_input_owner(P.cycle choices current)cache relay q(P.actual choices current)Physical Valid.
 have[id[request[Tag[Reached Accepted]]]]:=IMFetchNonemptyRequestTags.IMFetchNonemptyRequestTags.entry_request choices initial whole(P.cycle choices current)(P.previous choices current)cache relay q tail entry Joint At.
 have Queue:O.queued choices current q=Some entry::rest.
 { rewrite /O.queued HW TW FW(@to_nat_from_nat_bounded 2 head HB)(@to_nat_from_nat_bounded 2 tail TB).
   have Boolean:forall b,~~is_zero[::b]=b by destruct b;reflexivity.
   by rewrite Boolean Order. }
 have Sorted:=O.actual_order choices reset_sample initial whole current cache relay q first Init Domain Flow.
 rewrite Queue /M.ids /= /M.request_id Tag /= in Sorted.
 have Greater:List.Forall(fun newer=>Nat.lt id newer)(M.ids rest).
 { inversion Sorted;subst. assumption. }
 have SourcePC:Store.acc 46394%num(J.capture_store entry)=FetchRequestUserOrigin.FetchRequestUserOrigin.pc(T.value(J.request_tag entry)).
 { destruct Witness as[old[oldinputs[oldstates[oldrelay[oldview[History[Same SourcePC]]]]]]]. exact SourcePC. }
 have SourceNPC:=FetchRequestTagPNPC.FetchRequestTagPNPC.same_entry_tag choices entry Witness.
 exists entry,rest,id,request. split;first exact Queue. split;first exact Tag. split;first exact Greater.
 split;first exact Reached. split;first exact Accepted. split;first by rewrite PC SourcePC Tag.
 rewrite NPC SourceNPC Tag /FetchRequestNextPC.FetchRequestNextPC.next_pc ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 exact(low_low _ (leqnn 39)).
Qed.
Theorem actual_prefix_head choices reset_sample initial whole current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 46570%num(A.lane_store(P.actual choices current)))=false ->
 exists cache relay q first entry rest id request,
 F.flow choices initial whole current cache relay q first /\
 O.queued choices current q=Some entry::rest /\J.request_tag entry=Some(id,request) /\
 List.Forall(fun newer=>Nat.lt id newer)(M.ids rest) /\
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id request /\H.accepted request /\
 Store.acc 46566%num(A.lane_store(P.actual choices current))=C.fit(Fuint 39)(FetchRequestUserOrigin.FetchRequestUserOrigin.pc(T.value(Some(id,request)))) /\
 Store.acc 46564%num(A.lane_store(P.actual choices current))=FetchRequestNextPC.FetchRequestNextPC.next_pc(T.value(Some(id,request))).
Proof.
 move=>Init Domain Execution Valid.
 have[cache[relay[q[first Flow]]]]:=F.actual_prefix choices reset_sample initial whole current records Init Domain Execution.
 have[entry[rest[id[request Facts]]]]:=actual_head choices reset_sample initial whole current cache relay q first Init Domain Flow Valid.
 exists cache,relay,q,first,entry,rest,id,request. exact(conj Flow Facts).
Qed.
Print Assumptions actual_prefix_head.
End IMFetchInputRequestHead.
