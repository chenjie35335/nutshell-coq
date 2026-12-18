From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution
 FakeCacheStateRegister FakeCacheStateBits FakeCacheStateCone FakeCacheStep
 XbarAcceptedSource XbarSourceRegister FakeCacheSourceHold FakeCacheRequestOrigin.
Module FakeCacheCPUOccupancy.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module K := FakeCacheStateCone.FakeCacheStateCone.
Import ActualFlatEdgeView ActualRegisterLane.
Definition cpu store := is_zero(Store.acc 3436%num store)=false /\ Store.acc 7196%num store=[::false;false].
Theorem arrived choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 cpu (C.next_registers(view_state view)) ->
 is_zero(Store.acc 59%num(lane_store view))=true /\
 ((Store.acc 3515%num(lane_store view)=[::true] /\
 C.fit(Fuint 2)(Store.acc 7258%num(lane_store view))=[::false;false]) \/ cpu(lane_store view)).
Proof.
 move=> Init Trace [Live Source].
 have [accepted [mmio [memreq [memresp [mmioreq [mmiodone [released [a [b [c [Front Next]]]]]]]]]]] :=
 FakeCacheStep.FakeCacheStep.actual choices init start xs phase previous sample states view Init Trace.
 rewrite Next in Live.
 case Reset:(is_zero(Store.acc 59%num(lane_store view))) in Live; last discriminate.
 split; first exact Reset.
 have Cases:=FakeCacheRequestOrigin.FakeCacheRequestOrigin.cause accepted mmio memreq memresp mmioreq mmiodone released a b c Live.
 destruct Cases as [Accepted|OldBusy].
 - have Pulse:=FakeCacheRequestOrigin.FakeCacheRequestOrigin.field_value _ _ _ 3515%num(Fuint 1)[::accepted] Front
   ltac:(unfold K.frontier; right; by left).
   rewrite Accepted in Pulse.
   have Captured:=XbarAcceptedSource.XbarAcceptedSource.captured choices init start xs phase previous sample states view Init Trace Reset Pulse.
   left. exact(conj Pulse (Logic.eq_trans(Logic.eq_sym Captured)Source)).
 - have State:=FakeCacheRequestOrigin.FakeCacheRequestOrigin.field_value _ _ _ 3436%num(Fuint 3)[::a;b;c] Front
   ltac:(unfold K.frontier; by left).
   have Busy:=Logic.eq_trans(f_equal is_zero State)OldBusy.
   have Held:=FakeCacheSourceHold.FakeCacheSourceHold.cache_pending choices init start xs phase previous sample states view Init Trace Reset Busy.
   right. exact(conj Busy (Logic.eq_trans(Logic.eq_sym Held)Source)).
Qed.
Print Assumptions arrived.
End FakeCacheCPUOccupancy.
