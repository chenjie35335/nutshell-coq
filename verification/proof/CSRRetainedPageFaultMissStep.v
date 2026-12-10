From Coq Require Import List ZArith PArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CSRRetainedPageFaultMissMath CSRRetainedPageFaultCancel CSRRetainedPageFaultClear DUTMemoryWalkerMissPredecessor.
Module CSRRetainedPageFaultMissStep.
Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem next_miss_fields_raw_clear {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 size(Store.acc 4286%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->size(Store.acc 4288%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b;c] ->
 is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 DUTMemoryWalkerMissPredecessor.DUTMemoryWalkerMissPredecessor.miss(Store.acc 4298%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true ->
 Store.acc 4301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 4299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Need Out State NoHit NextMiss.
 have[Raw[Load[Store Hit]]]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.actual_fields view a b c Need Out State.
 have Next:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4297 view).
 cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node]in Next.
 rewrite Next Raw in NextMiss.
 case Reset:(is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in NextMiss;last discriminate NextMiss.
 change(DUTMemoryWalkerMissPhaseMath.DUTMemoryWalkerMissPhaseMath.miss3(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4297_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4297_1[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4297_2[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))=true)in NextMiss.
 have HitFalse:DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4936_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)=false.
 { rewrite Hit in NoHit. destruct(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4936_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));last reflexivity. discriminate NoHit. }
 have[BL BS]:=CSRRetainedPageFaultMissMath.CSRRetainedPageFaultMissMath.next_miss_faults_clear a b c(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)HitFalse NextMiss.
 split;[by rewrite Load BL|by rewrite Store BS].
Qed.
Theorem next_miss_fields_clear {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 size(Store.acc 4286%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->size(Store.acc 4288%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b;c] ->
 is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 DUTMemoryWalkerMissPredecessor.DUTMemoryWalkerMissPredecessor.miss(Store.acc 4298%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true ->
 Store.acc 4302%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\Store.acc 4300%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=>Need Out State NoHit Miss.
 have[Load Store]:=next_miss_fields_raw_clear view a b c Need Out State NoHit Miss.
 exact(CSRRetainedPageFaultCancel.CSRRetainedPageFaultCancel.next_raw_clear view Load Store).
Qed.
Theorem next_miss_raw_clear choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 DUTMemoryWalkerMissPredecessor.DUTMemoryWalkerMissPredecessor.miss(Store.acc 4298%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true ->
 Store.acc 4301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 4299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>NoHit NextMiss.
 have Need:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.NeedFlush.
 have Out:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.AlreadyOut.
 have Walk:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState.
 have[a[b[c State]]]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.three_bits _ Walk.
 exact(next_miss_fields_raw_clear view a b c Need Out State NoHit NextMiss).
Qed.
Theorem next_miss_clear choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 DUTMemoryWalkerMissPredecessor.DUTMemoryWalkerMissPredecessor.miss(Store.acc 4298%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true ->
 Store.acc 4302%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\Store.acc 4300%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=>NoHit Miss. have[Load Store]:=next_miss_raw_clear choices p0 p1 older i0 s0 i1 s1 before view NoHit Miss.
 exact(CSRRetainedPageFaultCancel.CSRRetainedPageFaultCancel.next_raw_clear view Load Store).
Qed.
Print Assumptions next_miss_raw_clear.
Print Assumptions next_miss_clear.
End CSRRetainedPageFaultMissStep.
