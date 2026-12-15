From Coq Require Import List ZArith PArith Bool.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CSRPageFaultReturnMath DUTMemoryRequestPipelineFaultBindings DUTMemoryRequestPipelineReturnActual DUTMemoryRequestPipelineReturnStep DUTMemoryRequestPipelineControl DUTPageFaultSources.
Module CSRPageFaultPredecessorReturn.
Definition late_response(store:Store.t):bool:=
 (Store.acc 4298%num store==from_nat 3 2) &&
 (~~is_zero(Store.acc 3644%num store)&& ~~is_zero(Store.acc 3607%num store)) &&
 ~~(~~is_zero(Store.acc 4286%num store)|| ~~is_zero(Store.acc 3604%num store)).
Lemma mode_not_return2 store:Store.acc 4298%num store<>from_nat 3 2 ->late_response store=false.
Proof. move=> Different. unfold late_response. case Same:(Store.acc 4298%num store==from_nat 3 2);last reflexivity. exfalso;apply Different;exact(eqP Same). Qed.
Lemma response_inactive store:is_zero(Store.acc 3607%num store)=true ->late_response store=false.
Proof. move=>Off. by rewrite /late_response Off /= !andbF. Qed.
Lemma actual_late_response {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)a b c:
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b;c] ->
 CSRPageFaultReturnMath.CSRPageFaultReturnMath.late_return[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)=late_response(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Mode. unfold CSRPageFaultReturnMath.CSRPageFaultReturnMath.late_return,late_response.
 unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5059_0,DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5093_0,DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5005_0,DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3644_0,DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3607_0,DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4286_0,DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3604_0,DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values.
 rewrite Mode. by destruct a,b,c.
Qed.
Theorem raw_no_query_no_late choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (event:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store event)=[::false] ->
 late_response(ActualRegisterLane.ActualRegisterLane.lane_store event)=false ->
 Store.acc 4301%num(ActualRegisterLane.ActualRegisterLane.lane_store event)=[::false] /\Store.acc 4299%num(ActualRegisterLane.ActualRegisterLane.lane_store event)=[::false].
Proof.
 move=>Query NoLate.
 have NeedWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before event DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.NeedFlush.
 have OutWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before event DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.AlreadyOut.
 have WalkWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before event DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState.
 have[a[b[c Mode]]]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.three_bits _ WalkWidth.
 have[State[Load[Store Hit]]]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.actual_fields event a b c NeedWidth OutWidth Mode.
 have NoHit:DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4936_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values event)=false.
 { by rewrite /DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4936_0 /DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_3622_0 /DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_3622 event)Query. }
 have ClearLate:CSRPageFaultReturnMath.CSRPageFaultReturnMath.late_return[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values event)=false by rewrite(actual_late_response event a b c Mode).
 have[ZeroLoad ZeroStore]:=CSRPageFaultReturnMath.CSRPageFaultReturnMath.no_hit_no_late_return _ _ NoHit ClearLate.
 split;[by rewrite Load ZeroLoad|by rewrite Store ZeroStore].
Qed.
Theorem next_no_query_no_late choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (event:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store event)=[::false] ->
 late_response(ActualRegisterLane.ActualRegisterLane.lane_store event)=false ->
 Store.acc 4302%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state event))=[::false] /\Store.acc 4300%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state event))=[::false].
Proof.
 move=>Query NoLate. have[Load Store]:=raw_no_query_no_late choices p0 p1 older i0 s0 i1 s1 before event Query NoLate.
 have NextLoad:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value event DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4301 event).
 have NextStore:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value event DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4299 event).
 cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node]in NextLoad,NextStore.
 rewrite NextLoad NextStore Load Store. by case:(is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store event))).
Qed.
Theorem following_no_query_no_late choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (completed:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (current:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store completed)=[::false] ->
 late_response(ActualRegisterLane.ActualRegisterLane.lane_store completed)=false ->
 Store.acc 1055%num(ActualRegisterLane.ActualRegisterLane.lane_store current)=[::false] /\
 Store.acc 1053%num(ActualRegisterLane.ActualRegisterLane.lane_store current)=[::false].
Proof.
 move=> Query NoLate.
 have[Load Store]:=next_no_query_no_late choices p0 p1 older i0 s0 i1 s1 before completed Query NoLate.
 have CarryLoad:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices p1 p2 s0 i1 s1 i2 s2 completed current DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault.
 have CarryStore:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices p1 p2 s0 i1 s1 i2 s2 completed current DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault.
 cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg]in CarryLoad,CarryStore.
 have AliasLoad:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection current 3643%num 4302%num 1(DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.statement_by_index 67(erefl true))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3643 current).
 have AliasStore:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection current 3642%num 4300%num 1(DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.statement_by_index 68(erefl true))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3642 current).
 have SharedLoad:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection current 1055%num 3643%num 1 ltac:(apply DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.control_equation_pending;cbn[DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.control_equation_statements List.In];tauto)(DUTPageFaultSources.DUTPageFaultSources.field_type current 1055%num(erefl true)).
 have SharedStore:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection current 1053%num 3642%num 1 ltac:(apply DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.control_equation_pending;cbn[DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.control_equation_statements List.In];tauto)(DUTPageFaultSources.DUTPageFaultSources.field_type current 1053%num(erefl true)).
 split.
 - by rewrite SharedLoad AliasLoad CarryLoad Load.
 - by rewrite SharedStore AliasStore CarryStore Store.
Qed.
Print Assumptions raw_no_query_no_late.
Print Assumptions following_no_query_no_late.
End CSRPageFaultPredecessorReturn.
