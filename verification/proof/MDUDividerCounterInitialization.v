From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane RFInitializationBase MDURegisterTransport MDUDividerCounterRegister.
Module MDUDividerCounterInitialization.
Theorem initial_counter_zero choices inputs states:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 exists state,LoCircuit.LoCircuit.state_at[::]states=Some state /\
 Store.acc 44497%num(LoCircuit.LoCircuit.current_values state)=zeros 6 /\
 Store.acc 44497%num(LoCircuit.LoCircuit.next_registers state)=zeros 6.
Proof.
 move=>Run. exact(RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts 44497%num 6 44394%num
 MDUDividerCounterRegister.MDUDividerCounterRegister.dp MDUDividerCounterRegister.MDUDividerCounterRegister.ds Logic.eq_refl MDUDividerCounterRegister.MDUDividerCounterRegister.declaration MDUDividerCounterRegister.MDUDividerCounterRegister.after MDUDividerCounterRegister.MDUDividerCounterRegister.pending_frame Run).
Qed.
Theorem first_counter_zero choices initial_inputs initial phase inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 Store.acc 44497%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 6.
Proof.
 move=>Run. have[state[Root[Current Next]]]:=initial_counter_zero choices initial_inputs initial Run.
 rewrite(MDURegisterTransport.MDURegisterTransport.current_carry view 44497%num(Fuint 6)44394%num MDUDividerCounterRegister.MDUDividerCounterRegister.dp MDUDividerCounterRegister.MDUDividerCounterRegister.ds state Root MDUDividerCounterRegister.MDUDividerCounterRegister.declaration MDUDividerCounterRegister.MDUDividerCounterRegister.after MDUDividerCounterRegister.MDUDividerCounterRegister.pending_frame).
 exact Next.
Qed.
Print Assumptions initial_counter_zero.
Print Assumptions first_counter_zero.
End MDUDividerCounterInitialization.
