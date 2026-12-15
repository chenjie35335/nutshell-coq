From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCFetchPendingPhysicalListStep.
Module IMCFetchRequestSourceList.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Definition entry_source(entry:option FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.entry):FetchRequestTagHistory.FetchRequestTagHistory.source:=match entry with None=>None|Some e=>FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.request_tag e end.
Definition queued choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)(q:FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.queue):seq FetchRequestTagHistory.FetchRequestTagHistory.source:=map entry_source(IMCFetchPhysicalRequestOrder.IMCFetchPhysicalRequestOrder.queued choices current q).
Definition pending_sources(pending:FetchRequestTagHistory.FetchRequestTagHistory.source):seq FetchRequestTagHistory.FetchRequestTagHistory.source:=match pending with None=>[::]|Some tag=>[::Some tag]end.
Lemma map_behead_entries entries:map entry_source(behead entries)=behead(map entry_source entries).
Proof. by destruct entries. Qed.
Theorem actual_step choices initial whole before after cache relay q seed head enq reset:
 IMCFetchPhysicalTagFlow.IMCFetchPhysicalTagFlow.flow choices initial whole before cache relay q seed ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 head<4 ->Store.acc 47263%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=from_nat 2 head ->
 Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::enq] ->
 Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=[::reset] ->
 exists dequeue,
 queued choices after(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.update q reset head enq(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.Entry(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))cache))=
 if IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))then[::]else
 (if dequeue then behead(queued choices before q)else queued choices before q)++
 (if ~~is_zero(Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))then[::cache]else[::]).
Proof.
 move=>Flow Link Bound Head Enq Reset.
 have[dequeue Order]:=IMCFetchPendingPhysicalListStep.IMCFetchPendingPhysicalListStep.actual_step choices initial whole before after cache relay q seed head enq reset Flow Link Bound Head Enq Reset.
 exists dequeue. rewrite/queued Order.
 case:(IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)));first reflexivity.
 rewrite map_cat. destruct dequeue;rewrite ?map_behead_entries.
 all:destruct(~~is_zero(Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))));reflexivity.
Qed.
End IMCFetchRequestSourceList.
