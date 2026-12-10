From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel RFInitializationBase DUTLSUOwnerStateBindings DUTLSUNonAtomicStateEdge ActualFlatEdgeView ActualRegisterLane.
Module DUTLSUStateInitialization.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module B:=DUTLSUOwnerStateBindings.DUTLSUOwnerStateBindings.
Definition lane:=B.OwnerState.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Theorem initial_idle choices inputs states :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] inputs true=Some states ->
 exists state,C.state_at [::] states=Some state /\
 Store.acc 44938%num(C.current_values state)=[::false;false;false] /\
 Store.acc 44938%num(C.next_registers state)=[::false;false;false].
Proof.
 intros Run.
 exact(RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices F.Initial 1 [::lo_module_0] 0%num [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts 44938%num 3 41575%num
 (B.decl_prefix lane)(B.decl_suffix lane) Logic.eq_refl
 (B.decl_split lane)(B.decl_after lane)(DUTLSUNonAtomicStateEdge.DUTLSUNonAtomicStateEdge.pending_frame lane) Run).
Qed.
Theorem first_edge_idle choices initial_inputs initial phase inputs states
 (view:V.edge_view choices phase initial inputs states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] initial_inputs true=Some initial ->
 Store.acc 44938%num(L.lane_store view)=[::false;false;false].
Proof.
 intros Initialize.
 have [state [Root [_ Next]]]:=initial_idle choices initial_inputs initial Initialize.
 have Carry:=L.lane_current_carry view 44938%num 3 41575%num
 (B.decl_prefix lane)(B.decl_suffix lane) state Root (B.decl_split lane)(B.decl_after lane)
 (DUTLSUNonAtomicStateEdge.DUTLSUNonAtomicStateEdge.pending_frame lane).
 exact(Logic.eq_trans Carry Next).
Qed.
Print Assumptions initial_idle.
Print Assumptions first_edge_idle.
End DUTLSUStateInitialization.
