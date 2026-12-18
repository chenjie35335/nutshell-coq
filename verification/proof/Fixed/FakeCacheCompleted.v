From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot CheckerRows CheckerWiring
 FakeCacheStateRegister FakeCacheStateBits FakeCacheStateCone FakeCacheStep
 XbarAcceptedSource XbarSourceRegister FakeCacheSourceHold FakeCacheRequestOrigin XbarCPUResponseReady FakeCacheRelease
 LSUResponseRoute XbarResponsePort XbarCacheResponse FakeCacheResponseState.
Module FakeCacheCompleted.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module K := FakeCacheStateCone.FakeCacheStateCone.
Import ActualFlatEdgeView ActualRegisterLane.
Lemma freed accepted mmio memreq memresp mmioreq mmiodone released a b c :
 [::a;b;c]=[::true;false;true] -> released=true ->
 K.next accepted mmio memreq memresp mmioreq mmiodone released a b c = 0.
Proof. intros H R. injection H as A B C. subst a b c released. reflexivity. Qed.
Lemma response_path : CheckerWiring.chain CheckerRows.CheckerRows.S.table CheckerRows.CheckerRows.S.base
 CheckerWiring.regs 1 211%num 3442%num [::99559].
Proof. vm_compute; reflexivity. Qed.
Theorem response choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 7196%num(lane_store view)=[::false;false] ->
 Store.acc 80190%num(lane_store view)=[::true] -> Store.acc 80161%num(lane_store view)=[::true] ->
 Store.acc 3436%num(C.next_registers(view_state view))=zeros 3.
Proof.
 move=> Init Trace Source Ready Valid.
 have[BusResponse BusReady]:=LSUResponseRoute.LSUResponseRoute.ports view Valid Ready.
 have Inner:=XbarResponsePort.XbarResponsePort.cpu choices init start xs phase previous sample states view Init Trace BusResponse.
 have CacheResponse:=XbarCacheResponse.XbarCacheResponse.cpu choices init start xs phase previous sample states view Init Trace Inner.
 have[State _]:=FakeCacheResponseState.FakeCacheResponseState.actual choices init start xs phase previous sample states view Init Trace CacheResponse.
 have CacheReady:=XbarCPUResponseReady.XbarCPUResponseReady.ready view Source BusReady.
 have Link:=CheckerWiring.path_value (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view)
 1 211%num 3442%num [::99559] response_path.
 have CacheValid:Store.acc 211%num(lane_store view)=[::true].
 { rewrite CacheResponse in Link. exact Link. }
 have Released:=FakeCacheRelease.FakeCacheRelease.response view CacheReady CacheValid.
 have [accepted [mmio [memreq [memresp [mmioreq [mmiodone [released [a [b [c [Front Next]]]]]]]]]]] :=
 FakeCacheStep.FakeCacheStep.actual choices init start xs phase previous sample states view Init Trace.
 have Current:=FakeCacheRequestOrigin.FakeCacheRequestOrigin.field_value _ _ _ 3436%num(Fuint 3)[::a;b;c]Front
 ltac:(unfold K.frontier; by left).
 have Release:=FakeCacheRequestOrigin.FakeCacheRequestOrigin.field_value _ _ _ 3506%num(Fuint 1)[::released]Front
 ltac:(unfold K.frontier; right; right; right; right; right; right; right; by left).
 have CurrentState:=Logic.eq_trans(Logic.eq_sym Current)State.
 have ReleaseWord:=Logic.eq_trans(Logic.eq_sym Release)Released.
 have ReleaseBit:=f_equal(fun xs=>head false xs)ReleaseWord.
 have Free:=freed accepted mmio memreq memresp mmioreq mmiodone released a b c CurrentState ReleaseBit.
 rewrite Free in Next.
 case Reset:(is_zero(Store.acc 59%num(lane_store view)))in Next; exact Next.
Qed.
Print Assumptions response.
End FakeCacheCompleted.
