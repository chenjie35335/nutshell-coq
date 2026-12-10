From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require RFInitializationBase MDUMultiplierRegister44893 MDUMultiplierRegister44892 MDUMultiplierRegister44890 MDUMultiplierRegister44891 MDUMultiplierBusyRegister.
Module MDUMultiplierInitialization.
Theorem initial_control_zero choices inputs states:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 exists state,LoCircuit.LoCircuit.state_at[::]states=Some state /\
Store.acc 44893%num(LoCircuit.LoCircuit.current_values state)=[::false] /\
Store.acc 44893%num(LoCircuit.LoCircuit.next_registers state)=[::false] /\
Store.acc 44892%num(LoCircuit.LoCircuit.current_values state)=[::false] /\
Store.acc 44892%num(LoCircuit.LoCircuit.next_registers state)=[::false] /\
Store.acc 44890%num(LoCircuit.LoCircuit.current_values state)=[::false] /\
Store.acc 44890%num(LoCircuit.LoCircuit.next_registers state)=[::false] /\
Store.acc 44891%num(LoCircuit.LoCircuit.current_values state)=[::false] /\
Store.acc 44891%num(LoCircuit.LoCircuit.next_registers state)=[::false] /\
Store.acc 44889%num(LoCircuit.LoCircuit.current_values state)=[::false] /\
Store.acc 44889%num(LoCircuit.LoCircuit.next_registers state)=[::false].
Proof.
 move=>Run.
 have[state0[Root0[Current0 Next0]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts 44893%num 1 44404%num
 MDUMultiplierRegister44893.MDUMultiplierRegister44893.dp MDUMultiplierRegister44893.MDUMultiplierRegister44893.ds Logic.eq_refl MDUMultiplierRegister44893.MDUMultiplierRegister44893.declaration MDUMultiplierRegister44893.MDUMultiplierRegister44893.after MDUMultiplierRegister44893.MDUMultiplierRegister44893.pending_frame Run.
 have[state1[Root1[Current1 Next1]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts 44892%num 1 44404%num
 MDUMultiplierRegister44892.MDUMultiplierRegister44892.dp MDUMultiplierRegister44892.MDUMultiplierRegister44892.ds Logic.eq_refl MDUMultiplierRegister44892.MDUMultiplierRegister44892.declaration MDUMultiplierRegister44892.MDUMultiplierRegister44892.after MDUMultiplierRegister44892.MDUMultiplierRegister44892.pending_frame Run.
 rewrite Root0 in Root1. injection Root1 as Equal1. subst state1.
 have[state2[Root2[Current2 Next2]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts 44890%num 1 44404%num
 MDUMultiplierRegister44890.MDUMultiplierRegister44890.dp MDUMultiplierRegister44890.MDUMultiplierRegister44890.ds Logic.eq_refl MDUMultiplierRegister44890.MDUMultiplierRegister44890.declaration MDUMultiplierRegister44890.MDUMultiplierRegister44890.after MDUMultiplierRegister44890.MDUMultiplierRegister44890.pending_frame Run.
 rewrite Root0 in Root2. injection Root2 as Equal2. subst state2.
 have[state3[Root3[Current3 Next3]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts 44891%num 1 44404%num
 MDUMultiplierRegister44891.MDUMultiplierRegister44891.dp MDUMultiplierRegister44891.MDUMultiplierRegister44891.ds Logic.eq_refl MDUMultiplierRegister44891.MDUMultiplierRegister44891.declaration MDUMultiplierRegister44891.MDUMultiplierRegister44891.after MDUMultiplierRegister44891.MDUMultiplierRegister44891.pending_frame Run.
 rewrite Root0 in Root3. injection Root3 as Equal3. subst state3.
 have[state4[Root4[Current4 Next4]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts 44889%num 1 44404%num
 MDUMultiplierBusyRegister.MDUMultiplierBusyRegister.dp MDUMultiplierBusyRegister.MDUMultiplierBusyRegister.ds Logic.eq_refl MDUMultiplierBusyRegister.MDUMultiplierBusyRegister.declaration MDUMultiplierBusyRegister.MDUMultiplierBusyRegister.after MDUMultiplierBusyRegister.MDUMultiplierBusyRegister.pending_frame Run.
 rewrite Root0 in Root4. injection Root4 as Equal4. subst state4.
 exists state0. repeat split;assumption.
Qed.
Print Assumptions initial_control_zero.
End MDUMultiplierInitialization.
