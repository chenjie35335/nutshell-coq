From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic ActualFlatEdgeView ActualRegisterLane DUTLSUInnerStateBindings RFInitializationBase.
Module DUTLSUInnerStateFrame.


Lemma initial_known l : DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.reg l \in nut_initial_known.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma pending_frame l : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets
 (DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.reg l)) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known _ Member
 (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (initial_known l))).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma current_carry choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) l :
 Store.acc (DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.reg l) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) =
 Store.acc (DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.reg l) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
Proof.
 have Carry := ActualRegisterLane.ActualRegisterLane.lane_current_carry after
 (DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.reg l) (DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.width l)
 (DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.clock l)
 (DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_prefix l)
 (DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_suffix l)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)
 (DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_split l)
 (DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_after l) (pending_frame l).
 exact Carry.
Qed.




Definition lane:=NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.InnerState.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Theorem initial_idle choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] inputs true=Some states ->
 exists state,firrtl.LoCircuit.LoCircuit.state_at [::] states=Some state /\
 Store.acc 45243%num(firrtl.LoCircuit.LoCircuit.current_values state)=[::false;false] /\
 Store.acc 45243%num(firrtl.LoCircuit.LoCircuit.next_registers state)=[::false;false].
Proof.
 intros Run.
 exact(RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts 45243%num 2 44961%num
 (NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_prefix lane)(NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_suffix lane) Logic.eq_refl
 (NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_split lane)(NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_after lane)(pending_frame lane) Run).
Qed.
Theorem first_edge_idle choices initial_inputs initial phase inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states) :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] initial_inputs true=Some initial ->
 Store.acc 45243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false].
Proof.
 intros Initialize.
 have [state [Root [_ Next]]]:=initial_idle choices initial_inputs initial Initialize.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view 45243%num 2 44961%num
 (NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_prefix lane)(NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_suffix lane) state Root (NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_split lane)(NutProof.DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.decl_after lane)
 (pending_frame lane).
 exact(Logic.eq_trans Carry Next).
Qed.
Print Assumptions initial_idle.
Print Assumptions first_edge_idle.

Print Assumptions current_carry.
End DUTLSUInnerStateFrame.
