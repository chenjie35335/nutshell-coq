From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import TLBExecution FrontendInitializationBase DUTFrontendPipelineBindings.
Module DUTFrontendPipelineInitial.
Theorem initial_valid_zero choices inputs states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::UpdatedNutCoreModel.lo_module_0]
 (0%num) [::] [::] inputs true=Some states ->
 exists state, LoCircuit.LoCircuit.state_at [::] states=Some state /\
 Store.acc (81517%num) (LoCircuit.LoCircuit.current_values state)=nseq 1 false /\
 Store.acc (81517%num) (LoCircuit.LoCircuit.next_registers state)=nseq 1 false.
Proof.
 intro Run.
 exact (FrontendInitializationBase.FrontendInitializationBase.initial_evaluation_register_zero
 choices LoFormalExpr.LoFormalExpr.Initial 1 [::UpdatedNutCoreModel.lo_module_0] (0%num) [::] [::] inputs states
 UpdatedNutCoreModel.lo_module_0_ports UpdatedNutCoreModel.lo_module_0_stmts (81517%num) 1 (1344%num)
 DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_prefix DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_suffix Logic.eq_refl
 DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_split DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_after
 DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_pending_frame Run).
Qed.
Theorem first_valid_zero choices initial_inputs initial phase inputs states
 (view:ActualFlatEdgeView.edge_view choices phase initial inputs states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::UpdatedNutCoreModel.lo_module_0]
 (0%num) [::] [::] initial_inputs true=Some initial ->
 Store.acc (81517%num) (ActualRegisterLane.lane_store view)=nseq 1 false.
Proof.
 intro Initialize.
 have [state [Root [_ Next]]]:=initial_valid_zero choices initial_inputs initial Initialize.
 have Carry:=ActualRegisterLane.lane_current_carry view (81517%num) 1 (1344%num)
 DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_prefix DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_suffix
 state Root DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_split DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_after
 DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_pending_frame.
 exact (Logic.eq_trans Carry Next).
Qed.
Theorem initial_word_zero choices inputs states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::UpdatedNutCoreModel.lo_module_0]
 (0%num) [::] [::] inputs true=Some states ->
 exists state, LoCircuit.LoCircuit.state_at [::] states=Some state /\
 Store.acc (81515%num) (LoCircuit.LoCircuit.current_values state)=nseq 64 false /\
 Store.acc (81515%num) (LoCircuit.LoCircuit.next_registers state)=nseq 64 false.
Proof.
 intro Run.
 exact (FrontendInitializationBase.FrontendInitializationBase.initial_evaluation_register_zero
 choices LoFormalExpr.LoFormalExpr.Initial 1 [::UpdatedNutCoreModel.lo_module_0] (0%num) [::] [::] inputs states
 UpdatedNutCoreModel.lo_module_0_ports UpdatedNutCoreModel.lo_module_0_stmts (81515%num) 64 (1344%num)
 DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_decl_prefix DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_decl_suffix Logic.eq_refl
 DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_decl_split DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_decl_after
 DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_pending_frame Run).
Qed.
Theorem first_word_zero choices initial_inputs initial phase inputs states
 (view:ActualFlatEdgeView.edge_view choices phase initial inputs states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::UpdatedNutCoreModel.lo_module_0]
 (0%num) [::] [::] initial_inputs true=Some initial ->
 Store.acc (81515%num) (ActualRegisterLane.lane_store view)=nseq 64 false.
Proof.
 intro Initialize.
 have [state [Root [_ Next]]]:=initial_word_zero choices initial_inputs initial Initialize.
 have Carry:=ActualRegisterLane.lane_current_carry view (81515%num) 64 (1344%num)
 DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_decl_prefix DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_decl_suffix
 state Root DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_decl_split DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_decl_after
 DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_pending_frame.
 exact (Logic.eq_trans Carry Next).
Qed.
Print Assumptions first_valid_zero.
Print Assumptions first_word_zero.
End DUTFrontendPipelineInitial.
