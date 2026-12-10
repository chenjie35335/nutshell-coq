From Coq Require Import List ZArith PArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CSRRetainedPageFaultNextModeMath DUTMemoryRequestPipelineNextFault.
Module CSRRetainedPageFaultNextMode.
Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem raw_fault_next_five_fields{choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 size(Store.acc 4286%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->size(Store.acc 4288%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b;c] ->
 is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 (Store.acc 4301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]\/Store.acc 4299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]) ->
 Store.acc 4297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 5.
Proof.
 move=>Need Out State NoHit Fault.
 have[Raw[Load[Store Hit]]]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.actual_fields view a b c Need Out State.
 have HitFalse:DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4936_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)=false.
 { rewrite Hit in NoHit. destruct(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4936_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));last reflexivity. discriminate NoHit. }
 have Active:DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4301_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)=true \/DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4299_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)=true.
 { destruct Fault as[LF|SF].
   - left. rewrite Load in LF. destruct(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4301_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));first reflexivity. discriminate LF.
   - right. rewrite Store in SF. destruct(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4299_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));first reflexivity. discriminate SF. }
 have[N0[N1 N2]]:=CSRRetainedPageFaultNextModeMath.CSRRetainedPageFaultNextModeMath.no_hit_fault_next_five a b c(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)HitFalse Active.
 by rewrite Raw N0 N1 N2.
Qed.
Theorem fault_next_five_fields{choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 size(Store.acc 4286%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->size(Store.acc 4288%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b;c] ->
 is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 (Store.acc 4302%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true]\/
 Store.acc 4300%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true]) ->
 Store.acc 4298%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 5.
Proof.
 move=>Need Out State NoHit Fault.
 have RawFault:=DUTMemoryRequestPipelineNextFault.DUTMemoryRequestPipelineNextFault.next_fault_raw view Fault.
 have Raw:=raw_fault_next_five_fields view a b c Need Out State NoHit RawFault.
 have Next:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4297 view).
 have NL:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4301 view).
 have NS:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4299 view).
 cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node]in Next,NL,NS.
 case Reset:(is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Next Reset Raw.
 - rewrite NL NS Reset in Fault. destruct Fault as[LF|SF];[discriminate LF|discriminate SF].
Qed.
Print Assumptions raw_fault_next_five_fields.
Print Assumptions fault_next_five_fields.
End CSRRetainedPageFaultNextMode.
