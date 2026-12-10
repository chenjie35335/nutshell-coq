From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTMemoryRequestPipelineRegisters DUTMemoryRequestPipelineReturnActual.
From NutProof Require DUTMemoryProductiveWalkerMath DUTMemoryRequestPipelineReturnStep DUTMemoryRequestPipelineControl DUTMemoryQueryAlreadyOutObserve DUTLSUPFRoute.
Module DUTMemoryProductiveWalkerStep.
Theorem successful_no_hit_returning choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 4.
Proof.
 move=>NoHit Capture.
 have NHit:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4936%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3622%num)(@Eref VarOrder.T 5440%num))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 3(erefl true)).
 have WordHit:=DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 4936%positive (@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3622%num)(@Eref VarOrder.T 5440%num)) (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4936 view)(erefl true)NHit.
 unfold DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values in WordHit. rewrite NoHit in WordHit.
 have T4959:TE.vtyp 4959%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.node_type_1;cbn[DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.targets_1 List.In];tauto. }
 have N4955:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4955%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 4936%num)(@Eref VarOrder.T 4959%num))(DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.statement_by_index 63(erefl true)).
 have Zero4955:=BooleanNodeZero.BooleanNodeZero.and_zero choices p1[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4955%num 4936%num 4959%num(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4936 view)T4959(or_introl WordHit)N4955.
 have T4953:TE.vtyp 4953%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.node_type_1;cbn[DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.targets_1 List.In];tauto. }
 have N4953:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4953%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 4298%num)(@Econst VarOrder.T(Fuint 3)[::false;false;true]))(DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.statement_by_index 61(erefl true)).
 have StateWord:=DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 4953%positive (@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 4298%num)(@Econst VarOrder.T(Fuint 3)[::false;false;true])) T4953(erefl true)N4953.
 case Bit:(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view 4953%positive)in StateWord.
 - have Width:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState.
   exact(DUTMemoryRequestPipelineSuccessfulNoFault.DUTMemoryRequestPipelineSuccessfulNoFault.return_guard_state view Width StateWord).
 - have Disabled:=DUTMemoryRequestPipelineFaultChoice.DUTMemoryRequestPipelineFaultChoice.rejected_state_disables_output view Zero4955 StateWord.
   rewrite Disabled in Capture. discriminate Capture.
Qed.
Theorem idle_empty_next choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0 ->is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 4298%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 0 /\ Store.acc 4302%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\ Store.acc 4300%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=>Mode Empty.
 have NeedWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.NeedFlush.
 have OutWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.AlreadyOut.
 have[Raw[Load[Store Hit]]]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.actual_fields view false false false NeedWidth OutWidth Mode.
 have Input:DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view 3622%positive=false.
 { unfold DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values.
   rewrite(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_3622 view)(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.fit_one_zero _ Empty). reflexivity. }
 have[B0[B1[B2[BL BS]]]]:=DUTMemoryProductiveWalkerMath.DUTMemoryProductiveWalkerMath.empty_idle(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)Input.
 rewrite B0 B1 B2 in Raw. rewrite BL in Load. rewrite BS in Store.
 have Next:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4297 view).
 have NL:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4301 view).
 have NS:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4299 view).
 cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node]in Next,NL,NS.
 rewrite Next NL NS Raw Load Store.
 by case:(is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Qed.
Theorem returning_transfer_next_idle choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 4 ->is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 4298%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 0.
Proof.
 move=>Mode Capture.
 have NeedWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.NeedFlush.
 have OutWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.AlreadyOut.
 have[Raw Rest]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.actual_fields view false false true NeedWidth OutWidth Mode.
 have[Out Ready]:=DUTMemoryQueryAlreadyOutObserve.DUTMemoryQueryAlreadyOutObserve.capture_fire_words view Capture.
 have OutBit:DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view 3700%positive=true by unfold DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values;rewrite Out.
 have ReadyBit:DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view 3616%positive=true by unfold DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values;rewrite Ready.
 have[B0[B1 B2]]:=DUTMemoryProductiveWalkerMath.DUTMemoryProductiveWalkerMath.returning_fire(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)ReadyBit OutBit.
 rewrite B0 B1 B2 in Raw.
 have Next:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4297 view).
 cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node]in Next.
 rewrite Next Raw.
 by case:(is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Qed.
Theorem idle_empty_current choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0 ->
 is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 3 0 /\
 Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
Proof.
 move=>Mode Empty.
 have[Walk[Load Store]]:=idle_empty_next choices p0 p1 older i0 s0 i1 s1 before view Mode Empty.
 have WCarry:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices p1 p2 s0 i1 s1 i2 s2 view after DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState.
 have LCarry:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices p1 p2 s0 i1 s1 i2 s2 view after DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault.
 have SCarry:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_carry choices p1 p2 s0 i1 s1 i2 s2 view after DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault.
 split;first by rewrite WCarry.
 apply(DUTLSUPFRoute.DUTLSUPFRoute.clear_route after).
 - by rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_3643 after)LCarry Load.
 - by rewrite(DUTLSUPFRoute.DUTLSUPFRoute.alias_3642 after)SCarry Store.
Qed.
Print Assumptions successful_no_hit_returning.
Print Assumptions idle_empty_next.
Print Assumptions returning_transfer_next_idle.
Print Assumptions idle_empty_current.
End DUTMemoryProductiveWalkerStep.
