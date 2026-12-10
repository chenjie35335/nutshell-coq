From Coq Require Import List ZArith PArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CSRRetainedPageFaultCancelMath DUTMemoryRequestPipelineReturnActual DUTMemoryRequestPipelineRegistersCarry DUTMemoryRequestPipelineNextFault DUTLSUPFRoute DUTPageFaultSources.
Module CSRRetainedPageFaultOrigin.
Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Definition response_origin store:Prop:=
 Store.acc 4298%num store=from_nat 3 2 /\
 is_zero(Store.acc 3644%num store)=false /\
 is_zero(Store.acc 3607%num store)=false /\
 is_zero(Store.acc 4286%num store)=true /\
 is_zero(Store.acc 3604%num store)=true.
Theorem raw_fault_origin choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 (Store.acc 4301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]\/Store.acc 4299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]) ->
 response_origin(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>NoHit Fault.
 have NeedWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.NeedFlush.
 have OutWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.AlreadyOut.
 have WalkWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState.
 have[a[b[c State]]]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.three_bits _ WalkWidth.
 have[Raw[Load[Store Hit]]]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.actual_fields view a b c NeedWidth OutWidth State.
 have HitFalse:DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4936_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)=false.
 { rewrite Hit in NoHit. destruct(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4936_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));last reflexivity. discriminate NoHit. }
 have Active:DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4301_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)=true \/DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4299_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)=true.
 { destruct Fault as[LF|SF].
   - left. rewrite Load in LF. destruct(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4301_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));first reflexivity. discriminate LF.
   - right. rewrite Store in SF. destruct(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4299_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));first reflexivity. discriminate SF. }
 have[Mode[Response Cancel]]:=CSRRetainedPageFaultCancelMath.CSRRetainedPageFaultCancelMath.no_hit_fault_origin _ _ HitFalse Active.
 unfold response_origin. split.
 - rewrite State. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5059_0 in Mode.
   destruct a,b,c;cbn in Mode;try discriminate Mode;reflexivity.
 - unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5093_0,DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3644_0,DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3607_0,DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values in Response.
   unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5005_0,DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4286_0,DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3604_0,DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values in Cancel.
   destruct(is_zero(Store.acc 3644%num(ActualRegisterLane.ActualRegisterLane.lane_store view))),
   (is_zero(Store.acc 3607%num(ActualRegisterLane.ActualRegisterLane.lane_store view))),
   (is_zero(Store.acc 4286%num(ActualRegisterLane.ActualRegisterLane.lane_store view))),
   (is_zero(Store.acc 3604%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));cbn in Response,Cancel;
   try discriminate Response;try discriminate Cancel;repeat split;reflexivity.
Qed.
Theorem current_fault_origin choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->
 (is_zero(Store.acc 1055%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false\/is_zero(Store.acc 1053%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false) ->
 response_origin(ActualRegisterLane.ActualRegisterLane.lane_store middle).
Proof.
 move=>NoHit Fault.
 have LoadWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p1 p2 s0 i1 s1 i2 s2 middle after DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault.
 have StoreWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p1 p2 s0 i1 s1 i2 s2 middle after DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault.
 have LA:=DUTLSUPFRoute.DUTLSUPFRoute.alias_1055 after.
 have SA:=DUTLSUPFRoute.DUTLSUPFRoute.alias_1053 after.
 rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_3643 after)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ LoadWidth)in LA.
 rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_3642 after)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ StoreWidth)in SA.
 have[load[store[Load[Store Rest]]]]:=DUTPageFaultSources.DUTPageFaultSources.shared_sources after.
 have NextFault:Store.acc 4302%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state middle))=[::true]\/
 Store.acc 4300%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state middle))=[::true].
 { destruct Fault as[LF|SF].
   - left. rewrite Load in LF. destruct load;last discriminate LF.
     rewrite(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices p1 p2 s0 i1 s1 i2 s2 middle after DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault)in LA.
     cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg]in LA. by rewrite -LA Load.
   - right. rewrite Store in SF. destruct store;last discriminate SF.
     rewrite(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices p1 p2 s0 i1 s1 i2 s2 middle after DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault)in SA.
     cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg]in SA. by rewrite -SA Store. }
 have Raw:=DUTMemoryRequestPipelineNextFault.DUTMemoryRequestPipelineNextFault.next_fault_raw middle NextFault.
 exact(raw_fault_origin choices p0 p1 older i0 s0 i1 s1 before middle NoHit Raw).
Qed.
Print Assumptions raw_fault_origin.
Print Assumptions current_fault_origin.
End CSRRetainedPageFaultOrigin.
