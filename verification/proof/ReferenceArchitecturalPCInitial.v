From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceArchitecturalPCBindings RFInitializationBase.
Module ReferenceArchitecturalPCInitial.
Theorem initialized_pc_zero choices initial_inputs initial:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 exists state,LoCircuit.LoCircuit.state_at[::]initial=Some state /\
 Store.acc 9699%num(LoCircuit.LoCircuit.next_registers state)=zeros 64.
Proof.
 move=>Initialize.
 have[state[Root[_ Zero]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs initial lo_module_0_ports lo_module_0_stmts 9699%num 64 8903%num ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.decl_prefix ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.decl_suffix(erefl _)ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.decl_split ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.decl_after ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.pending_frame Initialize.
 exists state. by split.
Qed.
Print Assumptions initialized_pc_zero.
End ReferenceArchitecturalPCInitial.
