From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalExpr.
From NutProof Require NutCoreModel NutCoreExecutionWitness NutCoreStaticGuards NutCoreSegmentPending NutCoreSegmentSetup NutCoreSegmentStart NutCoreSegmentCertificates NutCoreInitializationSome CSRReplayStaticInitial128 CSRReplayTopoTypes CSRReplayActualOriginalSettlement CSRReplayInitial128Success CSRReplayOutputCoverage FastLoEvaluation.
Module CSRReplayActualInitialSuccess.
Local Opaque NutCoreModel.lo_module_0_stmts NutCoreModel.lo_module_0_ports LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma seed_known_same : CSRReplayTopoTypes.CSRReplayTopoTypes.initial_known = NutCoreSegmentSetup.nut_seg_known.
Proof. unfold CSRReplayTopoTypes.CSRReplayTopoTypes.initial_known. rewrite <- CSRReplayInitial128Success.CSRReplayInitial128Success.actual_seed_known. exact NutCoreSegmentStart.nut_seg_start_known_correct. Qed.
Lemma seed_types_same : CSRReplayTopoTypes.CSRReplayTopoTypes.initial_types = LoCircuit.LoCircuit.type_env NutCoreModel.lo_module_0_ports NutCoreModel.lo_module_0_stmts.
Proof. unfold CSRReplayTopoTypes.CSRReplayTopoTypes.initial_types. reflexivity. Qed.
Local Opaque NutCoreModel.lo_module_0_stmts NutCoreModel.lo_module_0_ports CSRReplayTopoTypes.CSRReplayTopoTypes.initial_types CSRReplayTopoTypes.CSRReplayTopoTypes.initial_known.
Theorem actual_initial_success : exists state,
 LoFormalCircuit.LoFormalCircuit.eval_module NutCoreExecutionWitness.nut_witness_choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0]
 0%num [::] [::] NutCoreSegmentSetup.nut_seg_inputs true = Some state.
Proof.
 have [store [types [known Run]]]:=CSRReplayActualOriginalSettlement.CSRReplayActualOriginalSettlement.actual_original_settlement.
 have Outputs:=CSRReplayOutputCoverage.CSRReplayOutputCoverage.actual_outputs_known NutCoreExecutionWitness.nut_witness_choices LoFormalExpr.LoFormalExpr.Initial [::] [::NutCoreModel.lo_module_0] NutCoreSegmentSetup.nut_seg_memories Store.empty NutCoreSegmentSetup.nut_seg_child (size NutCoreSegmentPending.nut_segment_pending_ids) CSRReplayTopoTypes.CSRReplayTopoTypes.initial_known NutCoreSegmentStart.nut_seg_store_value CSRReplayTopoTypes.CSRReplayTopoTypes.initial_types [::] store types known [::] Run.
 rewrite seed_known_same seed_types_same in Run.
 have [regs Initialized]:=NutCoreInitializationSome.nut_seg_actual_initialization_start_store.
 exists (([::],LoCircuit.LoCircuit.ModuleState store NutCoreSegmentSetup.nut_seg_memories regs NutCoreSegmentSetup.nut_seg_memories Store.empty)::[::]).
 cbn [LoFormalCircuit.LoFormalCircuit.eval_module LoCircuit.LoCircuit.find_module LoCircuit.LoCircuit.module_id NutCoreModel.lo_module_0].
 rewrite eqxx. cbn [NutCoreModel.lo_module_0].
 rewrite NutCoreStaticGuards.nut_guard_ports_explicit NutCoreStaticGuards.nut_guard_supported.
 rewrite <- FastLoEvaluation.fast_uniq_correct.
 rewrite NutCoreStaticGuards.nut_guard_declared_unique.
 rewrite <- FastLoEvaluation.fast_uniq_correct.
 rewrite NutCoreStaticGuards.nut_guard_drivers_unique.
 have Valid : LoCircuit.LoCircuit.valid_sample NutCoreModel.lo_module_0_ports NutCoreSegmentSetup.nut_seg_inputs = true := NutCoreStaticGuards.nut_guard_zero_sample_valid.
 rewrite Valid. cbn [andb].
 unfold NutCoreSegmentSetup.nut_seg_initial_registers in Initialized. rewrite Initialized.
 have Count : size (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) = size NutCoreSegmentPending.nut_segment_pending_ids.
 { rewrite <- NutCoreSegmentPending.nut_segment_pending_code_correct. rewrite size_map. reflexivity. }
 change ((match LoFormalCircuit.LoFormalCircuit.settle NutCoreExecutionWitness.nut_witness_choices LoFormalExpr.LoFormalExpr.Initial [::] [::NutCoreModel.lo_module_0] NutCoreSegmentSetup.nut_seg_memories Store.empty NutCoreSegmentSetup.nut_seg_child
 (size (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts)) (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) NutCoreSegmentSetup.nut_seg_known NutCoreSegmentStart.nut_seg_store_value (LoCircuit.LoCircuit.type_env NutCoreModel.lo_module_0_ports NutCoreModel.lo_module_0_stmts) [::] with
 | Some (s,t,k,c) => if LoCircuit.LoCircuit.all_known (map LoCircuit.LoCircuit.port_id CSRReplayOutputCoverage.CSRReplayOutputCoverage.outputs) k then Some (([::],LoCircuit.LoCircuit.ModuleState s NutCoreSegmentSetup.nut_seg_memories regs NutCoreSegmentSetup.nut_seg_memories Store.empty)::c) else None
 | None => None end) = Some (([::],LoCircuit.LoCircuit.ModuleState store NutCoreSegmentSetup.nut_seg_memories regs NutCoreSegmentSetup.nut_seg_memories Store.empty)::[::])).
 rewrite Count Run Outputs. reflexivity.
Qed.
Print Assumptions actual_initial_success.
End CSRReplayActualInitialSuccess.
