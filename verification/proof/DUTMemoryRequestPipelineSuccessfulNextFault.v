From Coq Require Import List ZArith PArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTMemoryRequestPipelineAnyFaultBlocksOutput DUTMemoryRequestPipelineModeNoHitActual DUTMemoryRequestPipelineSuccessfulNoFault.
Module DUTMemoryRequestPipelineSuccessfulNextFault.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem successful_capture_raw_next_clear choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 4301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 4299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Capture.
 have N4301:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4301%num (@Eref VarOrder.T (5278%num))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 124(erefl true)).
 have N4299:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4299%num (@Eref VarOrder.T (5247%num))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 155(erefl true)).
 have N4936:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4936%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3622%num)) (@Eref VarOrder.T (5440%num)))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 3(erefl true)).
 have WordLoad:=DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 4301%positive (@Eref VarOrder.T (5278%num))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4301 view)(erefl true)N4301.
 have WordStore:=DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 4299%positive (@Eref VarOrder.T (5247%num))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4299 view)(erefl true)N4299.
 have WordHit:=DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 4936%positive (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3622%num)) (@Eref VarOrder.T (5440%num)))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4936 view)(erefl true)N4936.
 have Exclude:(Store.acc 4301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] \/Store.acc 4299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])->False.
 { move=> Fault. case Bit:(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view 4936%positive)in WordHit.
   - have Disabled:=DUTMemoryRequestPipelineAnyFaultBlocksOutput.DUTMemoryRequestPipelineAnyFaultBlocksOutput.any_hit_fault_disables_output view WordHit(or_intror Fault).
     rewrite Disabled in Capture. discriminate Capture.
   - have NoHit:is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite WordHit.
     have T4959:TE.vtyp 4959%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
     { apply DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.node_type_1;cbn[DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.targets_1 List.In];tauto. }
     have N4955:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4955%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (4936%num)) (@Eref VarOrder.T (4959%num)))(DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.statement_by_index 63(erefl true)).
     have Zero4955:=BooleanNodeZero.BooleanNodeZero.and_zero choices p1 [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4955%num 4936%num 4959%num(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4936 view)T4959(or_introl WordHit)N4955.
     have T4953:TE.vtyp 4953%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
     { apply DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.node_type_1;cbn[DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.targets_1 List.In];tauto. }
     have N4953:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4953%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4298%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]))(DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.statement_by_index 61(erefl true)).
     have StateWord:=DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 4953%positive (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4298%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; true])) T4953(erefl true)N4953.
     case StateBit:(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view 4953%positive)in StateWord.
     + have Width:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState.
       have Mode:=DUTMemoryRequestPipelineSuccessfulNoFault.DUTMemoryRequestPipelineSuccessfulNoFault.return_guard_state view Width StateWord.
       have[ZeroLoad ZeroStore]:=DUTMemoryRequestPipelineModeNoHitActual.DUTMemoryRequestPipelineModeNoHitActual.actual_mode_4_no_hit choices p0 p1 older i0 s0 i1 s1 before view Mode NoHit.
       destruct Fault as[Load|Store];[rewrite ZeroLoad in Load;discriminate Load|rewrite ZeroStore in Store;discriminate Store].
     + have Disabled:=DUTMemoryRequestPipelineFaultChoice.DUTMemoryRequestPipelineFaultChoice.rejected_state_disables_output view Zero4955 StateWord.
       rewrite Disabled in Capture. discriminate Capture. }
 split.
 - case Bit:(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view 4301%positive)in WordLoad;last exact WordLoad.
   exact(False_rect _(Exclude(or_introl WordLoad))).
 - case Bit:(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view 4299%positive)in WordStore;last exact WordStore.
   exact(False_rect _(Exclude(or_intror WordStore))).
Qed.
Theorem successful_capture_next_clear choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 4302%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\Store.acc 4300%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=> Capture. have[Load Store]:=successful_capture_raw_next_clear choices p0 p1 older i0 s0 i1 s1 before view Capture.
 have NextLoad:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4301 view).
 have NextStore:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4299 view).
 cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node]in NextLoad,NextStore.
 rewrite NextLoad NextStore Load Store.
 by case:(is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Qed.
Print Assumptions successful_capture_next_clear.
End DUTMemoryRequestPipelineSuccessfulNextFault.
