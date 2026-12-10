From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic ActualFlatEdgeView ActualRegisterLane DUTLSUInnerStateBindings RFInitializationBase.
Module DUTLSUInnerStateFrame.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module C := LoCircuit.LoCircuit.
Lemma initial_known l : DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.reg l \in nut_initial_known.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma pending_frame l : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets
 (DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.reg l)) (C.pending lo_module_0_stmts).
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known _ Member
 (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (initial_known l))).
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env TE.vtyp.
Lemma current_carry choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0) (after:V.edge_view choices p1 s0 i1 s1) l :
 Store.acc (DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.reg l) (C.current_values (V.view_state after)) =
 Store.acc (DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.reg l) (C.next_registers (V.view_state before)).
Proof.
 have Carry := ActualRegisterLane.ActualRegisterLane.lane_current_carry after
 (DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.reg l) (DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.width l)
 (DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.clock l)
 (DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_prefix l)
 (DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_suffix l)
 (V.view_state before) (V.view_root before)
 (DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_split l)
 (DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_after l) (pending_frame l).
 exact Carry.
Qed.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module B:=DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.
Definition lane:=B.InnerState.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Theorem initial_idle choices inputs states :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] inputs true=Some states ->
 exists state,C.state_at [::] states=Some state /\
 Store.acc 45243%num(C.current_values state)=[::false;false] /\
 Store.acc 45243%num(C.next_registers state)=[::false;false].
Proof.
 intros Run.
 exact(RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices F.Initial 1 [::lo_module_0] 0%num [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts 45243%num 2 44961%num
 (B.decl_prefix lane)(B.decl_suffix lane) Logic.eq_refl
 (B.decl_split lane)(B.decl_after lane)(pending_frame lane) Run).
Qed.
Theorem first_edge_idle choices initial_inputs initial phase inputs states
 (view:V.edge_view choices phase initial inputs states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] initial_inputs true=Some initial ->
 Store.acc 45243%num(L.lane_store view)=[::false;false].
Proof.
 intros Initialize.
 have [state [Root [_ Next]]]:=initial_idle choices initial_inputs initial Initialize.
 have Carry:=L.lane_current_carry view 45243%num 2 44961%num
 (B.decl_prefix lane)(B.decl_suffix lane) state Root (B.decl_split lane)(B.decl_after lane)
 (pending_frame lane).
 exact(Logic.eq_trans Carry Next).
Qed.
Print Assumptions initial_idle.
Print Assumptions first_edge_idle.

Print Assumptions current_carry.
End DUTLSUInnerStateFrame.
