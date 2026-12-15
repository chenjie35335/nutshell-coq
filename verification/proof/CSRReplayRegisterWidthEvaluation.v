From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require NutCoreModel CSRReplayRegisterWidths CSRReplayRegisterWidthInitial ActualFlatEdgeView LoInitialRegisterSnapshot.
Module CSRReplayRegisterWidthEvaluation.
Local Opaque NutCoreModel.lo_module_0_stmts NutCoreModel.lo_module_0_ports.
Theorem actual_evaluation_register_widths choices phase previous sample resetting states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1[::NutCoreModel.lo_module_0]0%num[::]previous sample resetting=Some states ->
 exists state,LoCircuit.LoCircuit.state_at[::]states=Some state /\
 CSRReplayRegisterWidths.CSRReplayRegisterWidths.registers_typed(LoCircuit.LoCircuit.next_registers state).
Proof.
 intros Run. destruct resetting.
 - have[state[ports[statements[store[Root[Lookup Initialized]]]]]]:=LoInitialRegisterSnapshot.LoInitialRegisterSnapshot.successful_initial_registers choices phase 1[::NutCoreModel.lo_module_0]0%num[::]previous sample states Run.
   have Top:LoCircuit.LoCircuit.find_module 0%num[::NutCoreModel.lo_module_0]=Some(@FInmod VarOrder.T 0%num NutCoreModel.lo_module_0_ports NutCoreModel.lo_module_0_stmts)by reflexivity.
   rewrite Top in Lookup. injection Lookup as Ports Statements. subst ports statements.
   exists state. split;first exact Root.
   exact(CSRReplayRegisterWidthInitial.CSRReplayRegisterWidthInitial.actual_initial_registers_typed _ _ _ _ _ _ _ _ Initialized).
 - have[view _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices phase previous sample states Run.
   exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   exact(CSRReplayRegisterWidths.CSRReplayRegisterWidths.actual_reset_fit_registers_typed _ _ _ _ _ _ _ _ (ActualFlatEdgeView.ActualFlatEdgeView.view_fits view)).
Qed.
Print Assumptions actual_evaluation_register_widths.
End CSRReplayRegisterWidthEvaluation.
