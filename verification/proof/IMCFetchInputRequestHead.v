From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCFetchPhysicalRequestOrder FetchQueueTaggedInputHead FetchRequestTagPNPC FetchRequestUserOrigin FetchRequestNextPC.
Module IMCFetchInputRequestHead.
Theorem actual_head choices reset_sample initial whole current cache relay q first:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.flow choices initial whole current cache relay q first ->
 is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 exists entry rest id request,
 IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued choices current q=Some entry::rest /\FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.request_tag entry=Some(id,request) /\
 List.Forall(fun newer=>Nat.lt id newer)(FetchRequestFIFOOrderMath.FetchRequestFIFOOrderMath.ids rest) /\
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id request /\IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.accepted request /\
 Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=LoCircuit.LoCircuit.fit(Fuint 39)(FetchRequestUserOrigin.FetchRequestUserOrigin.pc(FetchRequestTagHistory.FetchRequestTagHistory.value(Some(id,request)))) /\
 Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=FetchRequestNextPC.FetchRequestNextPC.next_pc(FetchRequestTagHistory.FetchRequestTagHistory.value(Some(id,request))).
Proof.
 move=>Init Domain Flow Valid.
 have[Joint _]:=IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.facts _ _ _ _ _ _ _ _ Flow.
 have Physical:=proj1(proj1(proj1 Joint)).
 have[head[tail[maybe[entry[rest[HB[TB[HW[TW[FW[Nonempty[At[Order[Age[Witness[PC[NPC Word]]]]]]]]]]]]]]]]]:=FetchQueueTaggedInputHead.FetchQueueTaggedInputHead.actual_input_owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)cache relay q(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)Physical Valid.
 have[id[request[Tag[Reached Accepted]]]]:=IMCFetchNonemptyRequestTags.IMCFetchNonemptyRequestTags.entry_request choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current)cache relay q tail entry Joint At.
 have Queue:IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued choices current q=Some entry::rest.
 { rewrite /IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued HW TW FW(@to_nat_from_nat_bounded 2 head HB)(@to_nat_from_nat_bounded 2 tail TB).
   have Boolean:forall b,~~is_zero[::b]=b by destruct b;reflexivity.
   by rewrite Boolean Order. }
 have Sorted:=IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.actual_order choices reset_sample initial whole current cache relay q first Init Domain Flow.
 rewrite Queue /FetchRequestFIFOOrderMath.FetchRequestFIFOOrderMath.ids /= /FetchRequestFIFOOrderMath.FetchRequestFIFOOrderMath.request_id Tag /= in Sorted.
 have Greater:List.Forall(fun newer=>Nat.lt id newer)(FetchRequestFIFOOrderMath.FetchRequestFIFOOrderMath.ids rest).
 { inversion Sorted;subst. assumption. }
 have SourcePC:Store.acc 46394%num(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.capture_store entry)=FetchRequestUserOrigin.FetchRequestUserOrigin.pc(FetchRequestTagHistory.FetchRequestTagHistory.value(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.request_tag entry)).
 { destruct Witness as[old[oldinputs[oldstates[oldrelay[oldview[History[Same SourcePC]]]]]]]. exact SourcePC. }
 have SourceNPC:=FetchRequestTagPNPC.FetchRequestTagPNPC.same_entry_tag choices entry Witness.
 exists entry,rest,id,request. split;first exact Queue. split;first exact Tag. split;first exact Greater.
 split;first exact Reached. split;first exact Accepted. split;first by rewrite PC SourcePC Tag.
 rewrite NPC SourceNPC Tag /FetchRequestNextPC.FetchRequestNextPC.next_pc ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 exact(low_low _ (leqnn 39)).
Qed.
Theorem actual_prefix_head choices reset_sample initial whole current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 exists cache relay q first entry rest id request,
 IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.flow choices initial whole current cache relay q first /\
 IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued choices current q=Some entry::rest /\FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.request_tag entry=Some(id,request) /\
 List.Forall(fun newer=>Nat.lt id newer)(FetchRequestFIFOOrderMath.FetchRequestFIFOOrderMath.ids rest) /\
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id request /\IMCFetchAcceptedQueueHistory.IMCFetchAcceptedQueueHistory.accepted request /\
 Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=LoCircuit.LoCircuit.fit(Fuint 39)(FetchRequestUserOrigin.FetchRequestUserOrigin.pc(FetchRequestTagHistory.FetchRequestTagHistory.value(Some(id,request)))) /\
 Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=FetchRequestNextPC.FetchRequestNextPC.next_pc(FetchRequestTagHistory.FetchRequestTagHistory.value(Some(id,request))).
Proof.
 move=>Init Domain Execution Valid.
 have[cache[relay[q[first Flow]]]]:=IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.actual_prefix choices reset_sample initial whole current records Init Domain Execution.
 have[entry[rest[id[request Facts]]]]:=actual_head choices reset_sample initial whole current cache relay q first Init Domain Flow Valid.
 exists cache,relay,q,first,entry,rest,id,request. exact(conj Flow Facts).
Qed.
End IMCFetchInputRequestHead.
