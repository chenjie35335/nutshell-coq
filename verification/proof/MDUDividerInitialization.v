From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane RFInitializationBase MDURegisterTransport MDUDividerStateRegister.
Module MDUDividerInitialization.
Theorem initial_state_zero choices inputs states:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 exists state,LoCircuit.LoCircuit.state_at[::]states=Some state /\
 Store.acc 44509%num(LoCircuit.LoCircuit.current_values state)=zeros 3 /\
 Store.acc 44509%num(LoCircuit.LoCircuit.next_registers state)=zeros 3.
Proof.
 move=>Run. exact(RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts 44509%num 3 44394%num
 MDUDividerStateRegister.MDUDividerStateRegister.dp MDUDividerStateRegister.MDUDividerStateRegister.ds Logic.eq_refl MDUDividerStateRegister.MDUDividerStateRegister.declaration MDUDividerStateRegister.MDUDividerStateRegister.after MDUDividerStateRegister.MDUDividerStateRegister.pending_frame Run).
Qed.
Theorem first_state_zero choices initial_inputs initial phase inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 Store.acc 44509%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 3.
Proof.
 move=>Run. have[state[Root[Current Next]]]:=initial_state_zero choices initial_inputs initial Run.
 rewrite(MDURegisterTransport.MDURegisterTransport.current_carry view 44509%num(Fuint 3)44394%num MDUDividerStateRegister.MDUDividerStateRegister.dp MDUDividerStateRegister.MDUDividerStateRegister.ds state Root MDUDividerStateRegister.MDUDividerStateRegister.declaration MDUDividerStateRegister.MDUDividerStateRegister.after MDUDividerStateRegister.MDUDividerStateRegister.pending_frame).
 exact Next.
Qed.
Print Assumptions initial_state_zero.
Print Assumptions first_state_zero.
End MDUDividerInitialization.
