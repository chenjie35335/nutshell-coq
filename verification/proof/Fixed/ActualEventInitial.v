From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot CheckerRows CheckerWiring
 EventPortCommit EventPortCommitRegisters CSRPortCursorBase.
From NutFixed Require Import EventPortRegisters MemorySource MemoryObservation X0Logic CSRZero CSRPortTrapPulse.
From NutFixed Require Import ActualEventOrigin.
Module ActualEventInitial.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem initialized b choices sample states:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]sample true=Some states ->
 exists old,C.state_at[::]states=Some old /\
 Store.acc(EventPortRegisters.EventPortRegisters.reg b)(C.current_values old)=zeros(EventPortRegisters.EventPortRegisters.width b) /\
 Store.acc(EventPortRegisters.EventPortRegisters.reg b)(C.next_registers old)=zeros(EventPortRegisters.EventPortRegisters.width b).
Proof.
 move=> Init.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[After /andP[_ Frame]]]]]] :=
 N.all_list_member _ _ _ _ EventPortRegisters.EventPortRegisters.checked(EventPortRegisters.EventPortRegisters.listed b).
 exact(TLBExecution.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1
 [::lo_module_0]0%num[::][::]sample states lo_module_0_ports lo_module_0_stmts
 (EventPortRegisters.EventPortRegisters.reg b)(EventPortRegisters.EventPortRegisters.width b)(EventPortRegisters.EventPortRegisters.clock b)
 (EventPortRegisters.EventPortRegisters.before(EventPortRegisters.EventPortRegisters.decl b))
 (EventPortRegisters.EventPortRegisters.after(EventPortRegisters.EventPortRegisters.decl b))
 nutcore_top_lookup(EventPortRegisters.EventPortRegisters.declared b)After Frame Init).
Qed.
Theorem first choices sample start phase input states(view:edge_view choices phase start input states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]sample true=Some start ->
 Store.acc 9942%num(lane_store view)=zeros 1.
Proof.
 move=> Init. have[old[Root[_ Zero]]]:=initialized EventPortRegisters.EventPortRegisters.V1 choices sample start Init.
 have Carry:=EventPortRegisters.EventPortRegisters.carry view EventPortRegisters.EventPortRegisters.V1 old Root.
 rewrite(path_value(ActualEdgeSnapshot.ActualEdgeSnapshot.snap view)1 9942%num 76623%num _ ActualEventOrigin.ActualEventOrigin.event_path)Carry Zero.
 exact(CSRZero.CSRZero.fit_zero 1 1).
Qed.
Theorem second choices sample start p0 input states p1 next_input next_states
 (v:edge_view choices p0 start input states)(w:edge_view choices p1 states next_input next_states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]sample true=Some start ->
 Store.acc 9942%num(lane_store w)=zeros 1.
Proof.
 move=> Init. have[old[Root[_ Zero]]]:=initialized EventPortRegisters.EventPortRegisters.V0 choices sample start Init.
 have Carry:=EventPortRegisters.EventPortRegisters.carry v EventPortRegisters.EventPortRegisters.V0 old Root.
 have Data:X0Logic.X0Logic.at_zero(lane_store v)76622%num.
 { exists 1. exact(Logic.eq_trans Carry Zero). }
 have V1:=ActualEventOrigin.ActualEventOrigin.zero_step v w EventPortRegisters.EventPortRegisters.V1 (or_intror Logic.eq_refl)Data.
 rewrite(path_value(ActualEdgeSnapshot.ActualEdgeSnapshot.snap w)1 9942%num 76623%num _ ActualEventOrigin.ActualEventOrigin.event_path)V1.
 exact(CSRZero.CSRZero.fit_zero 1 1).
Qed.
Print Assumptions initialized.
Print Assumptions first.
Print Assumptions second.
End ActualEventInitial.
