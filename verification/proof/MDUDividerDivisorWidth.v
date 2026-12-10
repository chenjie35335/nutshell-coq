From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane RFInitializationBase MDURegisterTransport MDUDividerRegister44501 EXFunctionHistory MDUResetCountdownHistory ParameterizedRFTransitionCone.
Module MDUDividerDivisorWidth.
Theorem initial_divisor_zero choices inputs states:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 exists state,LoCircuit.LoCircuit.state_at[::]states=Some state /\
 Store.acc 44501%num(LoCircuit.LoCircuit.current_values state)=zeros 64 /\
 Store.acc 44501%num(LoCircuit.LoCircuit.next_registers state)=zeros 64.
Proof.
 move=>Run. exact(RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts 44501%num 64 44394%num
 MDUDividerRegister44501.MDUDividerRegister44501.dp MDUDividerRegister44501.MDUDividerRegister44501.ds Logic.eq_refl MDUDividerRegister44501.MDUDividerRegister44501.declaration MDUDividerRegister44501.MDUDividerRegister44501.after MDUDividerRegister44501.MDUDividerRegister44501.pending_frame Run).
Qed.
Theorem first_divisor_zero choices initial_inputs initial phase inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 Store.acc 44501%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=>Run. have[state[Root[Current Next]]]:=initial_divisor_zero choices initial_inputs initial Run.
 rewrite(MDURegisterTransport.MDURegisterTransport.current_carry view 44501%num(Fuint 64)44394%num MDUDividerRegister44501.MDUDividerRegister44501.dp MDUDividerRegister44501.MDUDividerRegister44501.ds state Root MDUDividerRegister44501.MDUDividerRegister44501.declaration MDUDividerRegister44501.MDUDividerRegister44501.after MDUDividerRegister44501.MDUDividerRegister44501.pending_frame).
 exact Next.
Qed.
Theorem history_width choices k states tokens stores:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall previous inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states),
 size(Store.acc 44501%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 64.
Proof.
 move=>History. induction History as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores v0 v1 Past IH Eval];move=>previous nextinputs current.
 - rewrite -(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store view current)
   (first_divisor_zero choices ii initial _ inputs states view Init)size_zeros. reflexivity.
 - rewrite -(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store v1 current)
   (MDUDividerRegister44501.MDUDividerRegister44501.actual_current choices _ _ _ _ _ _ _ v0 v1)
   ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
Qed.
Print Assumptions history_width.
Print Assumptions initial_divisor_zero.
Print Assumptions first_divisor_zero.
End MDUDividerDivisorWidth.
