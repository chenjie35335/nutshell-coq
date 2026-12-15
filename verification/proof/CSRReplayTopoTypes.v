From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require NutCoreModel NutCoreSegmentCertificates NutCoreSegmentPending NutCoreSegmentSetup NutCoreSegmentStart NutCoreExecutionWitness FastKeyCertificates FastLoEvaluation KnownStoreWidths CSRReplayTopoOrder CSRReplayLinearSchedule CSRReplayStaticSchedule CSRReplayInitial128Success CSRReplayInitializedPrefixes.
Module CSRReplayTopoTypes.
Definition initial_types := LoCircuit.LoCircuit.type_env NutCoreModel.lo_module_0_ports NutCoreModel.lo_module_0_stmts.
Definition initial_known := CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known.
Definition initial_cache := FastKeyCertificates.key_set initial_known.
Local Opaque NutCoreModel.lo_module_0_stmts
 CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known
 LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending.
Local Transparent CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule.
Lemma initial_types_eq : initial_types =
 CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_types CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule.
Proof. unfold initial_types, CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule. reflexivity. Qed.
Lemma initial_known_eq : initial_known =
 CSRReplayStaticSchedule.CSRReplayStaticSchedule.schedule_known CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule.
Proof. unfold initial_known, CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_schedule. reflexivity. Qed.
Lemma seed_typed : KnownStoreWidths.KnownStoreWidths.typed_known initial_types initial_known NutCoreSegmentStart.nut_seg_store_value.
Proof. rewrite initial_types_eq initial_known_eq. exact CSRReplayInitial128Success.CSRReplayInitial128Success.actual_seed_typed. Qed.
Lemma seed_cache : FastLoEvaluation.known_cache_agrees initial_known initial_cache.
Proof. unfold initial_cache. exact (FastLoEvaluation.build_known_cache_correct initial_known). Qed.
Local Transparent NutCoreModel.lo_module_0_stmts
 CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known
 LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending.
Definition linear_result := CSRReplayLinearSchedule.CSRReplayLinearSchedule.linear_check
 NutCoreSegmentCertificates.nut_segment_code CSRReplayTopoOrder.CSRReplayTopoOrder.ids initial_known initial_types initial_cache.
Lemma linear_result_definition : linear_result =
 CSRReplayLinearSchedule.CSRReplayLinearSchedule.linear_check NutCoreSegmentCertificates.nut_segment_code
 CSRReplayTopoOrder.CSRReplayTopoOrder.ids initial_known initial_types initial_cache.
Proof. unfold linear_result. reflexivity. Qed.
Definition checked := match linear_result with Some _ => true | None => false end.
Lemma actual_types_checked : checked = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque linear_result NutCoreModel.lo_module_0_stmts CSRReplayTopoOrder.CSRReplayTopoOrder.ids.
Lemma actual_types_exist : exists types known, linear_result = Some (types,known).
Proof.
 have Check:=actual_types_checked. unfold checked in Check.
 destruct linear_result as [[types known]|] eqn:Run; last discriminate.
 exists types,known. reflexivity.
Qed.
Lemma topo_statements_actual : List.incl
 (map NutCoreSegmentCertificates.nut_segment_code CSRReplayTopoOrder.CSRReplayTopoOrder.ids) NutCoreModel.lo_module_0_stmts.
Proof.
 move=>st Member. apply List.in_map_iff in Member. destruct Member as [id [Equal Member]]. subst st.
 have Actual:=CSRReplayTopoOrder.CSRReplayTopoOrder.topo_member_actual id Member.
 have Pending : List.In (NutCoreSegmentCertificates.nut_segment_code id) (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts).
 { rewrite <- NutCoreSegmentPending.nut_segment_pending_code_correct. apply List.in_map. exact Actual. }
 apply List.filter_In in Pending. exact (proj1 Pending).
Qed.
(* This constructs a successful settlement in the checked topological order,
   solely as a complete type witness. It is not the original-order run. *)
Theorem actual_topological_type_witness : exists store types known,
 linear_result = Some (types,known) /\
 LoFormalCircuit.LoFormalCircuit.settle NutCoreExecutionWitness.nut_witness_choices LoFormalExpr.LoFormalExpr.Initial [::]
 [::NutCoreModel.lo_module_0] NutCoreSegmentSetup.nut_seg_memories Store.empty NutCoreSegmentSetup.nut_seg_child
 (size CSRReplayTopoOrder.CSRReplayTopoOrder.ids)
 (map NutCoreSegmentCertificates.nut_segment_code CSRReplayTopoOrder.CSRReplayTopoOrder.ids)
 initial_known NutCoreSegmentStart.nut_seg_store_value initial_types [::] = Some (store,types,known,[::]) /\
 KnownStoreWidths.KnownStoreWidths.typed_known types known store.
Proof.
 have [types [known Result]]:=actual_types_exist.
 have Checked : CSRReplayStaticSchedule.CSRReplayStaticSchedule.check_schedule
  (size CSRReplayTopoOrder.CSRReplayTopoOrder.ids)
  (map NutCoreSegmentCertificates.nut_segment_code CSRReplayTopoOrder.CSRReplayTopoOrder.ids)
  initial_known initial_types initial_cache = Some (types,known).
 { apply CSRReplayLinearSchedule.CSRReplayLinearSchedule.linear_is_checked_schedule.
   rewrite <- linear_result_definition. exact Result. }
 have [store [Run Typed]]:=CSRReplayStaticSchedule.CSRReplayStaticSchedule.checked_schedule_success
  NutCoreExecutionWitness.nut_witness_choices LoFormalExpr.LoFormalExpr.Initial [::] [::NutCoreModel.lo_module_0]
  NutCoreSegmentSetup.nut_seg_memories Store.empty NutCoreSegmentSetup.nut_seg_child
  (size CSRReplayTopoOrder.CSRReplayTopoOrder.ids)
  (map NutCoreSegmentCertificates.nut_segment_code CSRReplayTopoOrder.CSRReplayTopoOrder.ids)
  initial_known initial_types initial_cache NutCoreSegmentStart.nut_seg_store_value [::] types known
  topo_statements_actual seed_cache Checked
  NutCoreExecutionWitness.nut_witness_choices_well_formed
  seed_typed
  CSRReplayInitial128Success.CSRReplayInitial128Success.actual_initial_memories_typed.
 exists store,types,known. split; first exact Result. split; [exact Run|exact Typed].
Qed.
Print Assumptions actual_types_checked.
Print Assumptions actual_topological_type_witness.
End CSRReplayTopoTypes.
