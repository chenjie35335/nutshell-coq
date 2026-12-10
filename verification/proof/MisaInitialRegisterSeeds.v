From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel NutCoreStatic.
From NutProof Require RFInitializationBase MisaRegisterBindings MisaPendingEffect MisaOldStateFeedback ActualFlatEdgeView ActualRegisterLane.
Module MisaInitialRegisterSeeds.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module B:=MisaRegisterBindings.MisaRegisterBindings.
Module X:=MisaPendingEffect.MisaPendingEffect.
Module O:=MisaOldStateFeedback.MisaOldStateFeedback.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env nut_initial_known.
Definition seed:bits:=zeros 64.
(* These are evaluator Initial values of inactive-self declarations, not the
   architectural reset value0x8000000000141105 and not a reset-seen premise. *)
Theorem initial_dut choices inputs states:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 exists state,C.state_at[::]states=Some state /\Store.acc 41911%num(C.current_values state)=seed /\Store.acc 41911%num(C.next_registers state)=seed.
Proof.
 move=>Run. exact(RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts 41911%num 64 41545%num B.misa_dut_decl_prefix B.misa_dut_decl_suffix Logic.eq_refl B.misa_dut_decl_split B.misa_dut_decl_after X.dut_pending_frame Run).
Qed.
Theorem initial_delay choices inputs states:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 exists state,C.state_at[::]states=Some state /\Store.acc 41912%num(C.current_values state)=seed /\Store.acc 41912%num(C.next_registers state)=seed.
Proof.
 move=>Run. exact(RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts 41912%num 64 41545%num B.misa_delay_decl_prefix B.misa_delay_decl_suffix Logic.eq_refl B.misa_delay_decl_split B.misa_delay_decl_after X.delay_pending_frame Run).
Qed.
Theorem initial_reference choices inputs states:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 exists state,C.state_at[::]states=Some state /\Store.acc 9697%num(C.current_values state)=seed /\Store.acc 9697%num(C.next_registers state)=seed.
Proof.
 move=>Run. exact(RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts 9697%num 64 8903%num B.misa_reference_decl_prefix B.misa_reference_decl_suffix Logic.eq_refl B.misa_reference_decl_split B.misa_reference_decl_after O.reference_pending_frame Run).
Qed.
Theorem first_dut choices initial_inputs initial phase inputs states(view:V.edge_view choices phase initial inputs states):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->Store.acc 41911%num(A.lane_store view)=seed.
Proof.
 move=>Initialize. have[state[Root[_ Next]]]:=initial_dut choices initial_inputs initial Initialize.
 exact(Logic.eq_trans(A.lane_current_carry view 41911%num 64 41545%num B.misa_dut_decl_prefix B.misa_dut_decl_suffix state Root B.misa_dut_decl_split B.misa_dut_decl_after X.dut_pending_frame)Next).
Qed.
Theorem first_delay choices initial_inputs initial phase inputs states(view:V.edge_view choices phase initial inputs states):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->Store.acc 41912%num(A.lane_store view)=seed.
Proof.
 move=>Initialize. have[state[Root[_ Next]]]:=initial_delay choices initial_inputs initial Initialize.
 exact(Logic.eq_trans(A.lane_current_carry view 41912%num 64 41545%num B.misa_delay_decl_prefix B.misa_delay_decl_suffix state Root B.misa_delay_decl_split B.misa_delay_decl_after X.delay_pending_frame)Next).
Qed.
Theorem first_reference choices initial_inputs initial phase inputs states(view:V.edge_view choices phase initial inputs states):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->Store.acc 9697%num(A.lane_store view)=seed.
Proof.
 move=>Initialize. have[state[Root[_ Next]]]:=initial_reference choices initial_inputs initial Initialize.
 exact(Logic.eq_trans(A.lane_current_carry view 9697%num 64 8903%num B.misa_reference_decl_prefix B.misa_reference_decl_suffix state Root B.misa_reference_decl_split B.misa_reference_decl_after O.reference_pending_frame)Next).
Qed.
Print Assumptions first_dut.
Print Assumptions first_delay.
Print Assumptions first_reference.
End MisaInitialRegisterSeeds.
