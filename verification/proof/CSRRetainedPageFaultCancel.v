From Coq Require Import List ZArith PArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CSRRetainedPageFaultClear CSRRetainedPageFaultCancelMath DUTMemoryRequestPipelineReturnActual DUTMemoryRequestPipelineRegistersCarry.
Module CSRRetainedPageFaultCancel.
Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Definition canceled store:=is_zero(Store.acc 4286%num store)=false \/is_zero(Store.acc 3604%num store)=false.
Definition no_response store:=is_zero(Store.acc 3644%num store)=true \/is_zero(Store.acc 3607%num store)=true.
Theorem raw_clear choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 (canceled(ActualRegisterLane.ActualRegisterLane.lane_store view)\/no_response(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 4301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 4299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>NoHit Event.
 have NeedWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.NeedFlush.
 have OutWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.AlreadyOut.
 have WalkWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState.
 have[a[b[c State]]]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.three_bits _ WalkWidth.
 have[Raw[Load[Store Hit]]]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.actual_fields view a b c NeedWidth OutWidth State.
 have HitFalse:DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4936_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)=false.
 { rewrite Hit in NoHit.
   destruct(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4936_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));last reflexivity. discriminate NoHit. }
 have Both:DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4301_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)=false /\
 DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4299_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)=false.
 { destruct Event as[Canceled|Response].
   - apply(CSRRetainedPageFaultCancelMath.CSRRetainedPageFaultCancelMath.canceled_no_hit_clear _ _ HitFalse).
     unfold canceled in Canceled.
     unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5005_0,DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4286_0,DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3604_0,DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values.
     destruct Canceled as[Need|Flush];[by rewrite Need|by rewrite Flush /= orbT].
   - apply(CSRRetainedPageFaultCancelMath.CSRRetainedPageFaultCancelMath.no_response_no_hit_clear _ _ HitFalse).
     unfold no_response in Response.
     unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5093_0,DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3644_0,DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3607_0,DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values.
     destruct Response as[Valid|Ready];[rewrite Valid|rewrite Ready];[reflexivity|by rewrite andbF]. }
 destruct Both as[BL BS]. split;[by rewrite Load BL|by rewrite Store BS].
Qed.
Theorem next_raw_clear {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 4301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 4299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 4302%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\
 Store.acc 4300%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=>Load Store.
 have NL:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4301 view).
 have NS:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4299 view).
 cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node]in NL,NS.
 rewrite NL NS Load Store. by case:(is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Qed.
Theorem current_clear choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->
 (canceled(ActualRegisterLane.ActualRegisterLane.lane_store middle)\/no_response(ActualRegisterLane.ActualRegisterLane.lane_store middle)) ->
 Store.acc 1055%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false] /\
 Store.acc 1053%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
Proof.
 move=>NoHit Event.
 have[Load Store]:=raw_clear choices p0 p1 older i0 s0 i1 s1 before middle NoHit Event.
 have[NL NS]:=next_raw_clear middle Load Store.
 exact(CSRRetainedPageFaultClear.CSRRetainedPageFaultClear.next_clear_current choices p1 p2 s0 i1 s1 i2 s2 middle after NL NS).
Qed.
Print Assumptions raw_clear.
Print Assumptions current_clear.
End CSRRetainedPageFaultCancel.
