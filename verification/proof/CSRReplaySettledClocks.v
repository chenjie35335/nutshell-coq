From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalNodeEquations.
From NutProof Require NutCoreModel NutCoreStatic TypeFlowCertificates X0ConnectionEquations CSRReplayMemoryControlTypes CSRReplayClockTreeValues.
Module CSRReplaySettledClocks.
Lemma initial_clock_known : List.In 60%num NutCoreStatic.nut_initial_known.
Proof. apply LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in. vm_compute. reflexivity. Qed.
Local Opaque NutCoreModel.lo_module_0_stmts NutCoreStatic.nut_initial_known CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types.
Theorem actual_settled_clocks choices phase path modules memories reads child fuel store types children final_store final_types final_known final_children :
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types final_types ->
 LoFormalCircuit.LoFormalCircuit.settle choices phase path modules memories reads child fuel (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) NutCoreStatic.nut_initial_known store types children = Some (final_store,final_types,final_known,final_children) ->
 Store.acc 60%num store = [::true] ->
 forall r, List.In (@Sreg VarOrder.T r) NutCoreModel.lo_module_0_stmts -> Store.acc (clock r) final_store = [::true].
Proof.
 intros Types Run Input.
 have Equations:=X0ConnectionEquations.X0ConnectionEquations.successful_settle_connection_equations choices phase path modules memories reads child fuel _ NutCoreStatic.nut_initial_known store types children final_store final_types final_known final_children Run NutCoreStatic.nut_pending_targets_nodup NutCoreStatic.nut_pending_targets_disjoint_initial_known.
 have [executed History]:=LoFormalNodeEquations.LoFormalNodeEquations.successful_settle_history choices phase path modules memories reads child fuel _ NutCoreStatic.nut_initial_known store types children final_store final_types final_known final_children Run.
 have Outside : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 60%num) (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts).
 { apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent.
   intro Target. exact (NutCoreStatic.nut_pending_targets_disjoint_initial_known 60%num Target initial_clock_known). }
 have Frame:=LoFormalNodeEquations.LoFormalNodeEquations.history_store_frame choices phase path modules memories reads child _ NutCoreStatic.nut_initial_known store types children executed final_store final_types final_known final_children 60%num History Outside.
 apply (CSRReplayClockTreeValues.CSRReplayClockTreeValues.actual_clocks_high choices phase path final_types final_store Types Equations).
 rewrite Frame. exact Input.
Qed.
Print Assumptions actual_settled_clocks.
End CSRReplaySettledClocks.
