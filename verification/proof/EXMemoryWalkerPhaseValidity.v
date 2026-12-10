From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowExecution DUTMemoryRequestPipelineSuccessfulNoFault DUTMemoryRequestPipelineControl DUTLSUPFRoute.
From NutProof Require DUTMemoryWalkerPhaseMath DUTMemoryRequestPipelineInitialFaultClear DUTMemoryRequestPipelineReturnStep.
Module EXMemoryWalkerPhaseValidity.
Definition valid(word:bits):Prop:=exists a b c,word=[::a;b;c] /\ b&&c=false.
Theorem actual_next_valid {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 size(Store.acc 4286%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->
 size(Store.acc 4288%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b;c] ->
 b&&c=false ->
 valid(Store.acc 4298%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=>NeedWidth OutWidth Mode Good.
 have[Raw Rest]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.actual_fields view a b c NeedWidth OutWidth Mode.
 have High:=DUTMemoryWalkerPhaseMath.DUTMemoryWalkerPhaseMath.next_high_bits_valid a b c(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)Good.
 have Next:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4297 view).
 cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node]in Next.
 rewrite Next Raw.
 case Reset:(is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - exists (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4297_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)),(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4297_1[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)),(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4297_2[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)).
   split;first reflexivity. exact High.
 - exists false,false,false. split;reflexivity.
Qed.
Theorem execution_control_widths q choices initial whole k previous edge_inputs states view tokens stores entry labels cache query output:
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k previous edge_inputs states view tokens stores entry labels cache query output ->
 size(Store.acc 4286%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 /\
 size(Store.acc 4288%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1.
Proof.
 move=>E.
 destruct E as[initial_inputs first_inputs first_states first_view First Prefix FirstHistory|n older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Prior Prefix NextHistory].
 - have Need:=DUTMemoryRequestPipelineInitialFaultClear.DUTMemoryRequestPipelineInitialFaultClear.first_register_zero _ _ _ _ _ _ first_view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.NeedFlush First.
   have Out:=DUTMemoryRequestPipelineInitialFaultClear.DUTMemoryRequestPipelineInitialFaultClear.first_register_zero _ _ _ _ _ _ first_view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.AlreadyOut First.
   split;[by rewrite Need|by rewrite Out].
 - split.
   + exact(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices(LoFormalExpr.LoFormalExpr.Cycle n)(LoFormalExpr.LoFormalExpr.Cycle n.+1)older i0 s0 i1 s1 v0 v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.NeedFlush).
   + exact(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices(LoFormalExpr.LoFormalExpr.Cycle n)(LoFormalExpr.LoFormalExpr.Cycle n.+1)older i0 s0 i1 s1 v0 v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.AlreadyOut).
Qed.
Theorem execution_valid_phase q choices initial whole k previous edge_inputs states view tokens stores entry labels cache query output:
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k previous edge_inputs states view tokens stores entry labels cache query output ->
 valid(Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>E.
 induction E as[initial_inputs first_inputs first_states first_view First Prefix FirstHistory|n older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Prior IH Prefix NextHistory].
 - have Zero:=DUTMemoryRequestPipelineInitialFaultClear.DUTMemoryRequestPipelineInitialFaultClear.first_register_zero _ _ _ _ _ _ first_view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState First.
   rewrite Zero. exists false,false,false. split;reflexivity.
 - have[Need Out]:=execution_control_widths q choices initial whole n older i0 s0 v0 tokens stores entry labels cache query output Prior.
   destruct IH as[a[b[c[Mode Good]]]].
   have Next:=actual_next_valid v0 a b c Need Out Mode Good.
   have Carry:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle n)(LoFormalExpr.LoFormalExpr.Cycle n.+1)older i0 s0 i1 s1 v0 v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState.
   by rewrite Carry.
Qed.
Print Assumptions actual_next_valid.
Print Assumptions execution_control_widths.
Print Assumptions execution_valid_phase.
End EXMemoryWalkerPhaseValidity.
