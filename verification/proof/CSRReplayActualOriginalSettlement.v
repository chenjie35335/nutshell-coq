From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalExpr.
From NutProof Require NutCoreModel NutCoreSegmentCertificates NutCoreSegmentPending NutCoreSegmentSetup NutCoreSegmentStart NutCoreExecutionWitness CSRReplayTopoOrder CSRReplayTopoTypes CSRReplayCompleteTypeWitness CSRReplayFullTypeAgreement CSRReplayInitialTypeInvariant CSRReplayMemoryControlTypes CSRReplayTopoFrames CSRReplayInitial128Success CSRReplayReadyOrder CSRReplayOriginalSettlement.
Module CSRReplayActualOriginalSettlement.
Local Opaque NutCoreModel.lo_module_0_stmts CSRReplayTopoOrder.CSRReplayTopoOrder.ids NutCoreSegmentPending.nut_segment_pending_ids CSRReplayTopoTypes.CSRReplayTopoTypes.initial_known CSRReplayTopoTypes.CSRReplayTopoTypes.initial_types.
Lemma actual_ready_order : CSRReplayReadyOrder.CSRReplayReadyOrder.ready_order NutCoreSegmentCertificates.nut_segment_code CSRReplayTopoOrder.CSRReplayTopoOrder.ids CSRReplayTopoTypes.CSRReplayTopoTypes.initial_known.
Proof.
 have [types [known Run]]:=CSRReplayTopoTypes.CSRReplayTopoTypes.actual_types_exist.
 rewrite CSRReplayTopoTypes.CSRReplayTopoTypes.linear_result_definition in Run.
 exact (CSRReplayReadyOrder.CSRReplayReadyOrder.linear_check_ready_order _ _ _ _ _ _ _ CSRReplayTopoTypes.CSRReplayTopoTypes.seed_cache Run).
Qed.
Lemma actual_order_pending id : List.In id CSRReplayTopoOrder.CSRReplayTopoOrder.ids ->
 List.In (NutCoreSegmentCertificates.nut_segment_code id) (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts).
Proof.
 intro Member. rewrite <- NutCoreSegmentPending.nut_segment_pending_code_correct.
 apply List.in_map. exact (CSRReplayTopoOrder.CSRReplayTopoOrder.topo_member_actual id Member).
Qed.
Theorem actual_original_settlement : exists store types known,
 LoFormalCircuit.LoFormalCircuit.settle NutCoreExecutionWitness.nut_witness_choices LoFormalExpr.LoFormalExpr.Initial [::]
 [::NutCoreModel.lo_module_0] NutCoreSegmentSetup.nut_seg_memories Store.empty NutCoreSegmentSetup.nut_seg_child
 (size NutCoreSegmentPending.nut_segment_pending_ids)
 (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts)
 CSRReplayTopoTypes.CSRReplayTopoTypes.initial_known NutCoreSegmentStart.nut_seg_store_value CSRReplayTopoTypes.CSRReplayTopoTypes.initial_types [::] = Some (store,types,known,[::]).
Proof.
 have [full Full]:=CSRReplayCompleteTypeWitness.CSRReplayCompleteTypeWitness.actual_complete_type_table.
 have Initial:=CSRReplayInitialTypeInvariant.CSRReplayInitialTypeInvariant.initial_types_reflexive.
 rewrite CSRReplayCompleteTypeWitness.CSRReplayCompleteTypeWitness.initial_tables_same in Initial.
 have Known : CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.agree_known full CSRReplayTopoTypes.CSRReplayTopoTypes.initial_types CSRReplayTopoTypes.CSRReplayTopoTypes.initial_known.
 { have FullInitial:=proj1 Full.
   have K:=CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.initial_agree_known full CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types FullInitial CSRReplayInitialTypeInvariant.CSRReplayInitialTypeInvariant.initial_types_reflexive.
   rewrite CSRReplayCompleteTypeWitness.CSRReplayCompleteTypeWitness.initial_tables_same CSRReplayCompleteTypeWitness.CSRReplayCompleteTypeWitness.initial_known_same in K. exact K. }
 have InitialActual : TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types CSRReplayTopoTypes.CSRReplayTopoTypes.initial_types.
 { rewrite <- CSRReplayCompleteTypeWitness.CSRReplayCompleteTypeWitness.initial_tables_same. exact CSRReplayInitialTypeInvariant.CSRReplayInitialTypeInvariant.initial_types_reflexive. }
 have Run:=CSRReplayOriginalSettlement.CSRReplayOriginalSettlement.original_settlement_total
 NutCoreExecutionWitness.nut_witness_choices LoFormalExpr.LoFormalExpr.Initial [::] [::NutCoreModel.lo_module_0]
 NutCoreSegmentSetup.nut_seg_memories Store.empty NutCoreSegmentSetup.nut_seg_child
 NutCoreSegmentCertificates.nut_segment_code CSRReplayTopoOrder.CSRReplayTopoOrder.ids CSRReplayTopoTypes.CSRReplayTopoTypes.initial_known full
 (size NutCoreSegmentPending.nut_segment_pending_ids) Full actual_ready_order actual_order_pending
 NutCoreExecutionWitness.nut_witness_choices_well_formed CSRReplayInitial128Success.CSRReplayInitial128Success.actual_initial_memories_typed
 NutCoreSegmentPending.nut_segment_pending_ids CSRReplayTopoTypes.CSRReplayTopoTypes.initial_known CSRReplayTopoTypes.CSRReplayTopoTypes.initial_cache CSRReplayTopoTypes.CSRReplayTopoTypes.initial_types NutCoreSegmentStart.nut_seg_store_value [::]
 Logic.eq_refl (List.incl_refl _) CSRReplayTopoOrder.CSRReplayTopoOrder.actual_member_topo.
 have Covered : forall id, List.In id CSRReplayTopoOrder.CSRReplayTopoOrder.ids -> ~ List.In id NutCoreSegmentPending.nut_segment_pending_ids ->
 List.incl (LoFormalExecutionFacts.LoFormalExecutionFacts.action_targets (NutCoreSegmentCertificates.nut_segment_code id)) CSRReplayTopoTypes.CSRReplayTopoTypes.initial_known.
 { intros id Member Absent. exfalso. apply Absent. exact (CSRReplayTopoOrder.CSRReplayTopoOrder.topo_member_actual id Member). }
 have Result:=Run Covered CSRReplayTopoTypes.CSRReplayTopoTypes.seed_cache InitialActual Known CSRReplayTopoTypes.CSRReplayTopoTypes.seed_typed.
 rewrite NutCoreSegmentPending.nut_segment_pending_code_correct in Result. exact Result.
Qed.
Print Assumptions actual_original_settlement.
End CSRReplayActualOriginalSettlement.
