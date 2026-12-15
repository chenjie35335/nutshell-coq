From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalExpr.
From NutProof Require NutCoreModel NutCoreStatic NutCoreSegmentCertificates NutCoreSegmentPending FastLoEvaluation FastKeyCertificates KnownStoreWidths CSRReplayTopoOrder CSRReplayTopoTypes CSRReplayTopoFrames CSRReplayStaticInitial128 CSRReplayStaticAction CSRReplayMemoryControlTypes CSRReplayInitialTypeInvariant CSRReplayCompleteTypeWitness CSRReplayFullTypeAgreement CSRReplayActualOriginalSettlement CSRReplayOriginalSettlement CSRReplaySettledRegisterActions CSRReplaySettledMemoryActions CSRReplayOutputCoverage.
Module CSRReplayCombinationalActionsSuccess.
Lemma topo_known_same : CSRReplayTopoTypes.CSRReplayTopoTypes.initial_known = NutCoreStatic.nut_initial_known.
Proof. unfold CSRReplayTopoTypes.CSRReplayTopoTypes.initial_known. exact CSRReplaySettledRegisterActions.CSRReplaySettledRegisterActions.initial_known_same. Qed.
Lemma frame_known_same : CSRReplayTopoFrames.CSRReplayTopoFrames.initial_known = NutCoreStatic.nut_initial_known.
Proof. unfold CSRReplayTopoFrames.CSRReplayTopoFrames.initial_known. exact CSRReplaySettledRegisterActions.CSRReplaySettledRegisterActions.initial_known_same. Qed.
Lemma pending_count : size (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) = size NutCoreSegmentPending.nut_segment_pending_ids.
Proof. rewrite <- NutCoreSegmentPending.nut_segment_pending_code_correct. rewrite size_map. reflexivity. Qed.
Local Opaque NutCoreModel.lo_module_0_stmts NutCoreStatic.nut_initial_known CSRReplayTopoOrder.CSRReplayTopoOrder.ids NutCoreSegmentPending.nut_segment_pending_ids CSRReplayTopoTypes.CSRReplayTopoTypes.initial_known CSRReplayTopoFrames.CSRReplayTopoFrames.initial_known LoCircuit.LoCircuit.pending CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types.
Theorem actual_actions_success choices phase path modules memories reads child store initial_regs :
 LoFormalExpr.LoFormalExpr.well_formed_choices choices ->
 KnownStoreWidths.KnownStoreWidths.typed_known CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types NutCoreStatic.nut_initial_known store ->
 CSRReplayStaticAction.CSRReplayStaticAction.memories_typed memories -> Store.acc 60%num store = [::true] ->
 exists settled types known raw_regs next_regs next_memories next_reads,
 LoFormalCircuit.LoFormalCircuit.settle choices phase path modules memories reads child (size (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts)) (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) NutCoreStatic.nut_initial_known store CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types [::] = Some (settled,types,known,[::]) /\
 LoFormalCircuit.LoFormalCircuit.register_drives choices phase path NutCoreModel.lo_module_0_stmts (LoCircuit.LoCircuit.reg_ids NutCoreModel.lo_module_0_stmts) known settled types initial_regs = Some raw_regs /\
 LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase path NutCoreModel.lo_module_0_stmts known settled types raw_regs = Some next_regs /\
 LoCircuit.LoCircuit.edge_memories NutCoreModel.lo_module_0_stmts known settled memories reads = Some (next_memories,next_reads) /\
 LoCircuit.LoCircuit.all_known (map LoCircuit.LoCircuit.port_id CSRReplayOutputCoverage.CSRReplayOutputCoverage.outputs) known = true.
Proof.
 intros Well Typed Memories Input.
 have [full Full]:=CSRReplayCompleteTypeWitness.CSRReplayCompleteTypeWitness.actual_complete_type_table.
 have Initial:=CSRReplayInitialTypeInvariant.CSRReplayInitialTypeInvariant.initial_types_reflexive.
 have Known : CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.agree_known full CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types NutCoreStatic.nut_initial_known.
 { have K:=CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.initial_agree_known full _ (proj1 Full) Initial. rewrite frame_known_same in K. exact K. }
 have Seed : List.incl CSRReplayTopoTypes.CSRReplayTopoTypes.initial_known NutCoreStatic.nut_initial_known.
 { rewrite topo_known_same. exact (List.incl_refl _). }
 have Covered : forall id, List.In id CSRReplayTopoOrder.CSRReplayTopoOrder.ids -> ~ List.In id NutCoreSegmentPending.nut_segment_pending_ids -> List.incl (LoFormalExecutionFacts.LoFormalExecutionFacts.action_targets (NutCoreSegmentCertificates.nut_segment_code id)) NutCoreStatic.nut_initial_known.
 { intros id Member Absent. exfalso. exact (Absent (CSRReplayTopoOrder.CSRReplayTopoOrder.topo_member_actual id Member)). }
 have [settled [types [known Run]]]:=CSRReplayOriginalSettlement.CSRReplayOriginalSettlement.original_settlement_total choices phase path modules memories reads child NutCoreSegmentCertificates.nut_segment_code CSRReplayTopoOrder.CSRReplayTopoOrder.ids CSRReplayTopoTypes.CSRReplayTopoTypes.initial_known full (size NutCoreSegmentPending.nut_segment_pending_ids) Full CSRReplayActualOriginalSettlement.CSRReplayActualOriginalSettlement.actual_ready_order CSRReplayActualOriginalSettlement.CSRReplayActualOriginalSettlement.actual_order_pending Well Memories
 NutCoreSegmentPending.nut_segment_pending_ids NutCoreStatic.nut_initial_known (FastKeyCertificates.key_set NutCoreStatic.nut_initial_known) CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types store [::] Logic.eq_refl Seed CSRReplayTopoOrder.CSRReplayTopoOrder.actual_member_topo Covered (FastLoEvaluation.build_known_cache_correct _) Initial Known Typed.
 rewrite NutCoreSegmentPending.nut_segment_pending_code_correct in Run. rewrite <- pending_count in Run.
 have [raw [next_regs [Drives Fits]]]:=CSRReplaySettledRegisterActions.CSRReplaySettledRegisterActions.actual_register_actions choices phase path modules memories reads child _ store [::] settled types known [::] initial_regs Well Run Input.
 have [next_memories [next_reads Edges]]:=CSRReplaySettledMemoryActions.CSRReplaySettledMemoryActions.actual_memory_actions choices phase path modules memories reads child _ store [::] settled types known [::] Typed Memories Run Input.
 have Outputs:=CSRReplayOutputCoverage.CSRReplayOutputCoverage.actual_outputs_known choices phase path modules memories reads child _ NutCoreStatic.nut_initial_known store _ [::] settled types known [::] Run.
 exists settled,types,known,raw,next_regs,next_memories,next_reads. exact (conj Run (conj Drives (conj Fits (conj Edges Outputs)))).
Qed.
Print Assumptions actual_actions_success.
End CSRReplayCombinationalActionsSuccess.
