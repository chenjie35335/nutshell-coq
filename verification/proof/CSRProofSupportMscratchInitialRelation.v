From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MscratchRegisterBindings MscratchHistoryFrames RFInitializationBase.
Module CSRProofSupportMscratchInitialRelation.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env.
Theorem initialized_next_registers_agree choices initial_inputs initial :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] initial_inputs true=Some initial ->
 exists state, LoCircuit.LoCircuit.state_at [::] initial=Some state /\
 Store.acc 41899%num (LoCircuit.LoCircuit.next_registers state)=zeros 64 /\
 Store.acc 9683%num (LoCircuit.LoCircuit.next_registers state)=zeros 64.
Proof.
 intro Initialize.
 have [dut [DutRoot [_ DutZero]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] initial_inputs initial
 lo_module_0_ports lo_module_0_stmts 41899%num 64 41545%num
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_prefix MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_suffix Logic.eq_refl
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_split MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_after MscratchHistoryFrames.MscratchHistoryFrames.dut_pending_frame Initialize.
 have [reference [ReferenceRoot [_ ReferenceZero]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] initial_inputs initial
 lo_module_0_ports lo_module_0_stmts 9683%num 64 8903%num
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_prefix MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_suffix Logic.eq_refl
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_split MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_after
 (MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame 9683%num MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_initial_known) Initialize.
 rewrite DutRoot in ReferenceRoot. have Same:=Some_inj ReferenceRoot. subst reference.
 exists dut. split; first exact DutRoot. split; assumption.
Qed.
Print Assumptions initialized_next_registers_agree.
End CSRProofSupportMscratchInitialRelation.
