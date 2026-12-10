From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTMemoryRequestPipelineRegistersCarry DUTMemoryRequestPipelineFrame DUTMemoryRequestPipelineModeNoHitActual DUTMemoryRequestPipelineReturnStep DUTMemoryRequestPipelineControl RFInitializationBase BooleanNodeZero.
Module DUTMemoryRequestPipelineInitialFaultClear.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem initial_register_zero choices inputs states lane:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 exists state,LoCircuit.LoCircuit.state_at[::]states=Some state /\Store.acc(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg lane)(LoCircuit.LoCircuit.current_values state)=zeros(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width lane) /\Store.acc(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg lane)(LoCircuit.LoCircuit.next_registers state)=zeros(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width lane).
Proof.
 move=> Initialize.
 exact(RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg lane)(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width lane)(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.clock lane)(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.decl_prefix lane)(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.decl_suffix lane)(erefl _)(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.decl_split lane)(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.decl_after lane)(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.pending_frame lane)Initialize).
Qed.
Theorem first_register_zero choices initial_inputs initial phase inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states)lane:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->Store.acc(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg lane)(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width lane).
Proof.
 move=> Initialize.
 have[state[Root[_ Next]]]:=initial_register_zero _ _ _ lane Initialize.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg lane)(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width lane)(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.clock lane)(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.decl_prefix lane)(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.decl_suffix lane)state Root(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.decl_split lane)(DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.decl_after lane)(DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.pending_frame lane).
 by rewrite Carry Next.
Qed.
Theorem first_fault_clear choices initial_inputs initial phase inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 Store.acc 4302%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 4300%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof. move=> Initialize. split;[exact(first_register_zero _ _ _ _ _ _ view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault Initialize)|exact(first_register_zero _ _ _ _ _ _ view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault Initialize)]. Qed.
Theorem first_next_fault_clear choices initial_inputs initial phase inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 Store.acc 4302%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\Store.acc 4300%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=> Initialize.
 have Need:=first_register_zero _ _ _ _ _ _ view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.NeedFlush Initialize.
 have Out:=first_register_zero _ _ _ _ _ _ view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.AlreadyOut Initialize.
 have Walk:=first_register_zero _ _ _ _ _ _ view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState Initialize.
 have NeedWidth:size(Store.acc 4286%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Need.
 have OutWidth:size(Store.acc 4288%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Out.
 have Query:=DUTMemoryRequestPipelineFrame.DUTMemoryRequestPipelineFrame.first_edge_idle choices initial_inputs initial phase inputs states view DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.Query Initialize.
 have Zero3622:Store.acc 3622%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by rewrite(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.alias_3622 view)Query.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4936%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3622%num)) (@Eref VarOrder.T (5440%num)))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 3(erefl true)).
 have ZeroHit:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)4936%num 3622%num 5440%num(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3622 view)(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5440 view)(or_introl Zero3622)Node.
 have NoHit:is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite ZeroHit.
 have[Load Store]:=DUTMemoryRequestPipelineModeNoHitActual.DUTMemoryRequestPipelineModeNoHitActual.mode_0_no_hit view NeedWidth OutWidth Walk NoHit.
 have NextLoad:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4301 view).
 have NextStore:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4299 view).
 cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node]in NextLoad,NextStore.
 rewrite NextLoad NextStore Load Store. destruct(is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));split;reflexivity.
Qed.
Print Assumptions first_fault_clear.
Print Assumptions first_next_fault_clear.
End DUTMemoryRequestPipelineInitialFaultClear.
