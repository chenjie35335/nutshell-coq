From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchPendingPhysicalListStep.
Module IMFetchRequestSourceList.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module F:=IMFetchPhysicalTagFlow.IMFetchPhysicalTagFlow.
Module O:=IMFetchPhysicalRequestOrder.IMFetchPhysicalRequestOrder.
Module J:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Module C:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module T:=FetchRequestTagHistory.FetchRequestTagHistory.
Definition entry_source(entry:option J.entry):T.source:=match entry with None=>None|Some e=>J.request_tag e end.
Definition queued choices(current:P.point choices)(q:J.queue):seq T.source:=map entry_source(O.queued choices current q).
Definition pending_sources(pending:T.source):seq T.source:=match pending with None=>[::]|Some tag=>[::Some tag]end.
Lemma map_behead_entries entries:map entry_source(behead entries)=behead(map entry_source entries).
Proof. by destruct entries. Qed.
Theorem actual_step choices initial whole before after cache relay q seed head enq reset:
 F.flow choices initial whole before cache relay q seed ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 head<4 ->Store.acc 47263%num(A.lane_store(P.actual choices before))=from_nat 2 head ->
 Store.acc 48096%num(A.lane_store(P.actual choices before))=[::enq] ->
 Store.acc 46399%num(A.lane_store(P.actual choices before))=[::reset] ->
 exists dequeue,
 queued choices after(J.update q reset head enq(J.Entry(P.cycle choices before)(A.lane_store(P.actual choices before))cache))=
 if C.cancel(A.lane_store(P.actual choices before))then[::]else
 (if dequeue then behead(queued choices before q)else queued choices before q)++
 (if ~~is_zero(Store.acc 48096%num(A.lane_store(P.actual choices before)))then[::cache]else[::]).
Proof.
 move=>Flow Link Bound Head Enq Reset.
 have[dequeue Order]:=IMFetchPendingPhysicalListStep.IMFetchPendingPhysicalListStep.actual_step choices initial whole before after cache relay q seed head enq reset Flow Link Bound Head Enq Reset.
 exists dequeue. rewrite/queued Order.
 case:(C.cancel(A.lane_store(P.actual choices before)));first reflexivity.
 rewrite map_cat. destruct dequeue;rewrite ?map_behead_entries.
 all:destruct(~~is_zero(Store.acc 48096%num(A.lane_store(P.actual choices before))));reflexivity.
Qed.
Print Assumptions actual_step.
End IMFetchRequestSourceList.
