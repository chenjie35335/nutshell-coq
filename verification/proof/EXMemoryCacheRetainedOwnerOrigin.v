From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require EXMemoryPendingFlowExecution EXMemoryPendingFlowOwner.
Module EXMemoryCacheRetainedOwnerOrigin.
(* The cache accept token is deliberately not identified with the request owner. *)
Definition request_origin q choices initial whole
 (c:EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture)
 (e:EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture):Prop:=
 exists older inputs states tokens stores entry labels cache query output,
 exists view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle c))older inputs states,
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle c)older inputs states view tokens stores entry labels cache query output /\
 EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store c=ActualRegisterLane.ActualRegisterLane.lane_store view /\
 is_zero(Store.acc 3517%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 2 0 /\
 is_zero(Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle c)(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry=Some e /\
 ((output=None /\ is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
   EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle c /\
   EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store c) \/
  exists pending,output=Some pending /\
   EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_ex_token pending /\
   EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle pending /\
   EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store e=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store pending).
Definition retained q choices initial whole k(stores:nat->option Store.t)entry cache:Prop:=
 forall c,cache=Some c ->LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store c))=from_nat 2 0 ->
 exists e id issue,entry=Some e /\ EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id /\stores id=Some issue /\
 id<EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle c /\
 EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle c<k /\
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_cycle e<=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle c /\
 request_origin q choices initial whole c e.
End EXMemoryCacheRetainedOwnerOrigin.
