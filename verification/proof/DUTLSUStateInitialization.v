From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel RFInitializationBase DUTLSUOwnerStateBindings DUTLSUNonAtomicStateEdge ActualFlatEdgeView ActualRegisterLane.
Module DUTLSUStateInitialization.






Definition lane:=NutProof.DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.OwnerState.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Theorem initial_idle choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] inputs true=Some states ->
 exists state,firrtl.LoCircuit.LoCircuit.state_at [::] states=Some state /\
 Store.acc 44938%num(firrtl.LoCircuit.LoCircuit.current_values state)=[::false;false;false] /\
 Store.acc 44938%num(firrtl.LoCircuit.LoCircuit.next_registers state)=[::false;false;false].
Proof.
 intros Run.
 exact(RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts 44938%num 3 41575%num
 (NutProof.DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.decl_prefix lane)(NutProof.DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.decl_suffix lane) Logic.eq_refl
 (NutProof.DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.decl_split lane)(NutProof.DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.decl_after lane)(DUTLSUNonAtomicStateEdge.DUTLSUNonAtomicStateEdge.pending_frame lane) Run).
Qed.
Theorem first_edge_idle choices initial_inputs initial phase inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states) :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] initial_inputs true=Some initial ->
 Store.acc 44938%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false].
Proof.
 intros Initialize.
 have [state [Root [_ Next]]]:=initial_idle choices initial_inputs initial Initialize.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view 44938%num 3 41575%num
 (NutProof.DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.decl_prefix lane)(NutProof.DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.decl_suffix lane) state Root (NutProof.DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.decl_split lane)(NutProof.DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.decl_after lane)
 (DUTLSUNonAtomicStateEdge.DUTLSUNonAtomicStateEdge.pending_frame lane).
 exact(Logic.eq_trans Carry Next).
Qed.
Print Assumptions initial_idle.
Print Assumptions first_edge_idle.
End DUTLSUStateInitialization.
