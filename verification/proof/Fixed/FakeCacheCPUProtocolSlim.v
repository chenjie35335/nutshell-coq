From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel TLBExecution ActualEdgeSnapshot CheckerRows CheckerWiring FakeCacheCPUOccupancy FakeCacheCompleted
 XbarSelectedReady XbarCPUAccepted XbarResponsePort XbarResponseSource XbarCacheResponse
 FakeCacheResponseState LSUResponseRoute CacheLSUReset DTLBExitWidth.
Module FakeCacheCPUProtocolSlim.
Import ActualFlatEdgeView ActualRegisterLane.
Lemma request_path : CheckerWiring.chain CheckerRows.CheckerRows.S.table CheckerRows.CheckerRows.S.base
 CheckerWiring.regs 1 7222%num 3656%num [::95039;102740;99283].
Proof. vm_compute; reflexivity. Qed.
Theorem response choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 80190%num(lane_store view)=[::true] -> Store.acc 80161%num(lane_store view)=[::true] ->
 FakeCacheCPUOccupancy.FakeCacheCPUOccupancy.cpu(lane_store view).
Proof.
 move=> Init Trace Ready Valid.
 have[Bus _]:=LSUResponseRoute.LSUResponseRoute.ports view Valid Ready.
 have Inner:=XbarResponsePort.XbarResponsePort.cpu choices init start xs phase previous sample states view Init Trace Bus.
 have[Source _]:=XbarResponseSource.XbarResponseSource.actual choices init start xs phase previous sample states view Init Trace Inner.
 have CacheResponse:=XbarCacheResponse.XbarCacheResponse.cpu choices init start xs phase previous sample states view Init Trace Inner.
 have[State _]:=FakeCacheResponseState.FakeCacheResponseState.actual choices init start xs phase previous sample states view Init Trace CacheResponse.
 split; last exact Source. by rewrite State.
Qed.
Theorem retained choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 FakeCacheCPUOccupancy.FakeCacheCPUOccupancy.cpu(LoCircuit.LoCircuit.next_registers(view_state view)) ->
 is_zero(Store.acc 80175%num(lane_store view))=true /\
 ((Store.acc 92%num(lane_store view)=[::true] /\ Store.acc 3656%num(lane_store view)=[::true]) \/
 (FakeCacheCPUOccupancy.FakeCacheCPUOccupancy.cpu(lane_store view) /\ ~(Store.acc 80190%num(lane_store view)=[::true] /\ Store.acc 80161%num(lane_store view)=[::true]))).
Proof.
 move=> Init Trace Next.
 have[Normal Cases]:=FakeCacheCPUOccupancy.FakeCacheCPUOccupancy.arrived choices init start xs phase previous sample states view Init Trace Next.
 have Reset:=CacheLSUReset.CacheLSUReset.equal view.
 split; first exact(Logic.eq_trans(f_equal is_zero Reset)Normal).
 destruct Cases as [[Accepted Choice]|Old].
 - have Ready:=XbarSelectedReady.XbarSelectedReady.actual choices init start xs phase previous sample states view Init Trace Accepted Choice.
   have Valid:=XbarCPUAccepted.XbarCPUAccepted.valid choices init start xs phase previous sample states view Init Trace Accepted Choice.
   have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
   have Link:=CheckerWiring.path_value Snap 1 7222%num 3656%num [::95039;102740;99283] request_path.
   have Full:=DTLBExitWidth.DTLBExitWidth.restore view (Logic.eq_trans(Logic.eq_sym Link)Valid).
   left. exact(conj Ready Full).
 - right. split; first exact Old.
   move=>[Ready Valid].
   have[Busy Source]:=Old.
   have Done:=FakeCacheCompleted.FakeCacheCompleted.response choices init start xs phase previous sample states view Init Trace Source Ready Valid.
   have[NextBusy _]:=Next. rewrite Done in NextBusy. discriminate NextBusy.
Qed.
Print Assumptions response.
Print Assumptions retained.
End FakeCacheCPUProtocolSlim.
