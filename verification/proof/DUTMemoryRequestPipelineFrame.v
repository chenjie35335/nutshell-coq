From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic ActualFlatEdgeView ActualRegisterLane DUTMemoryRequestPipelineBindings RFInitializationBase.
Module DUTMemoryRequestPipelineFrame.
Lemma initial_known l : DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.reg l \in nut_initial_known.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma pending_frame l : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets
 (DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.reg l)) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known _ Member
 (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (initial_known l))).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma current_carry choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) l :
 Store.acc (DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.reg l) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) =
 Store.acc (DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.reg l) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
Proof.
 have Carry := ActualRegisterLane.ActualRegisterLane.lane_current_carry after
 (DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.reg l) (DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.width l)
 (DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.clock l)
 (DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.decl_prefix l)
 (DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.decl_suffix l)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (ActualFlatEdgeView.ActualFlatEdgeView.view_root before)
 (DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.decl_split l)
 (DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.decl_after l) (pending_frame l).
 exact Carry.
Qed.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Theorem initial_idle choices inputs states (lane:DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.lane) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] inputs true=Some states ->
 exists state,LoCircuit.LoCircuit.state_at [::] states=Some state /\
 Store.acc (DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.reg lane)(LoCircuit.LoCircuit.current_values state)=[::false] /\
 Store.acc (DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.reg lane)(LoCircuit.LoCircuit.next_registers state)=[::false].
Proof.
 intros Run.
 exact(RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.reg lane) 1 108%num
 (DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.decl_prefix lane)(DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.decl_suffix lane) Logic.eq_refl
 (DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.decl_split lane)(DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.decl_after lane)(pending_frame lane) Run).
Qed.
Theorem first_edge_idle choices initial_inputs initial phase inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states) (lane:DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.lane) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] initial_inputs true=Some initial ->
 Store.acc (DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.reg lane)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Initialize.
 have [state [Root [_ Next]]]:=initial_idle choices initial_inputs initial lane Initialize.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view (DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.reg lane) 1 108%num
 (DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.decl_prefix lane)(DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.decl_suffix lane) state Root (DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.decl_split lane)(DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.decl_after lane)
 (pending_frame lane).
 exact(Logic.eq_trans Carry Next).
Qed.
Print Assumptions initial_idle.
Print Assumptions first_edge_idle.

Print Assumptions current_carry.
End DUTMemoryRequestPipelineFrame.
