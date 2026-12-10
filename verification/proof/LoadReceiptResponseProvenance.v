From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require LoadDataReceiptHistory LoadAcceptedRawResponse EXMemoryReportQueueHistory.
Module LoadReceiptResponseProvenance.
Module H:=LoadDataReceiptHistory.LoadDataReceiptHistory.
Module Data:=LoadDataQueueContents.LoadDataQueueContents.
Module E:=MemoryQueueHistory.MemoryQueueHistory.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module Raw:=LoadAcceptedRawResponse.LoadAcceptedRawResponse.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Definition accepted_record choices(label:option J.capture)(value:bits):Prop:=
 exists cycle older i0 s0 i1 s1 tokens stores entry records
 (before:V.edge_view choices(F.Cycle cycle)older i0 s0)
 (response:V.edge_view choices(F.Cycle cycle.+1)s0 i1 s1),
 H.history choices cycle s0 tokens stores entry records /\
 R.eval_module choices(F.Cycle cycle.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 /\
 E.normal(E.event_of Data.queue(V.view_state response))=true /\
 E.enqueue(E.event_of Data.queue(V.view_state response))=true /\
 label=J.advance cycle(A.lane_store before)tokens entry /\
 value=Data.payload(V.view_state response) /\
 value=C.fit(Fuint 64)(Store.acc 1064%num(A.lane_store response)) /\
 is_zero(Store.acc 1808%num(A.lane_store response))=false /\
 is_zero(Store.acc 13%num(A.lane_store response))=false /\
 is_zero(Store.acc 1068%num(A.lane_store response))=false /\
 forall p2 i2 s2(writeback:V.edge_view choices p2 s1 i2 s2),
 is_zero(Store.acc 8256%num(A.lane_store response))=true \/
 Store.acc 7967%num(A.lane_store response)<>from_nat 3 1 \/
 Store.acc 8025%num(A.lane_store writeback)=Raw.accepted_result(A.lane_store response)value.
Lemma advance_guarded_forall(pred:H.record->Prop)ev entry value records:
 List.Forall pred records ->
 (E.normal ev=true ->E.enqueue ev=true ->pred(entry,value)) ->
 List.Forall pred(H.advance ev entry value records).
Proof.
 move=>Old New. unfold H.advance,Data.advance.
 case Normal:(E.normal ev);last constructor.
 apply List.Forall_app. split.
 - case:(E.dequeue ev);last exact Old. destruct records;first constructor. inversion Old;assumption.
 - case Enqueue:(E.enqueue ev);last constructor.
   constructor;[exact(New Normal Enqueue)|constructor].
Qed.
Theorem actual_records choices k states tokens stores entry records:
 H.history choices k states tokens stores entry records ->
 List.Forall(fun item:H.record=>accepted_record choices item.1 item.2)records.
Proof.
 move=>History. induction History as
 [initial_inputs initial k inputs states view Initialize Run|
 k older i0 s0 i1 s1 tokens stores entry records v0 v1 Past IH Run].
 - constructor.
 - apply advance_guarded_forall;first exact IH.
   move=>Normal Enqueue.
   have Accepted:is_zero(Store.acc 9358%num(A.lane_store v1))=false.
   { apply EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.lsb_true_nonzero.
     change(lsb(Store.acc 9358%num(A.lane_store v1))=true)in Enqueue. exact Enqueue. }
   have[Payload[Response[Read Backend]]]:=Raw.accepted_payload choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 v0 v1 Accepted.
   unfold accepted_record.
   exists k,older,i0,s0,i1,s1,tokens,stores,entry,records,v0,v1.
   split;first exact Past. split;first exact Run. split;first exact Normal. split;first exact Enqueue.
   split;first reflexivity. split;first reflexivity. split;first exact Payload.
   split;first exact Response. split;first exact Read. split;first exact Backend.
   move=>p2 i2 s2 writeback.
   exact(Raw.accepted_next_wb_cases choices(F.Cycle k)(F.Cycle k.+1)p2 older i0 s0 i1 s1 i2 s2 v0 v1 writeback Accepted).
Qed.
(* No nonempty or labelled-head condition is imposed externally. Each actual
   surviving data word carries its own accepted-response edge and FU1 case. *)
Theorem actual_head_cases choices k states tokens stores entry records:
 H.history choices k states tokens stores entry records ->
 records=[::] \/exists label value tail,records=(label,value)::tail /\accepted_record choices label value.
Proof.
 move=>History. have Facts:=actual_records choices k states tokens stores entry records History.
 destruct records as[|[label value]tail];first by left.
 right. exists label,value,tail. split;first reflexivity. exact(List.Forall_inv Facts).
Qed.
Print Assumptions actual_head_cases.
End LoadReceiptResponseProvenance.
