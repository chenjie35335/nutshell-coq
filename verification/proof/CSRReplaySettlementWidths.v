From Coq Require Import List Sorting.Permutation.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalNodeEquations.
From NutProof Require NutCoreModel KnownStoreWidths TypeFlowCertificates NutCoreMemoryReadTransport CSRReplayMemoryControlTypes CSRReplayRuntimeChecks CSRReplayStaticMemoryAction CSRReplayStaticAction CSRReplayInitialTypeInvariant.
Module CSRReplaySettlementWidths.
Local Opaque NutCoreModel.lo_module_0_stmts CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types.
Lemma pending_member st : List.In st (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) -> List.In st NutCoreModel.lo_module_0_stmts.
Proof. intro Member. unfold LoCircuit.LoCircuit.pending in Member. apply List.filter_In in Member. exact (proj1 Member). Qed.
Local Opaque LoCircuit.LoCircuit.pending.
Lemma actual_action_typed choices phase path modules memories reads child st store types known children next_store next_types produced next_children :
 List.In st (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) ->
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types types ->
 LoCircuit.LoCircuit.action_ready st known = true ->
 KnownStoreWidths.KnownStoreWidths.typed_known types known store ->
 CSRReplayStaticAction.CSRReplayStaticAction.memories_typed memories ->
 LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child st store types children = Some (next_store,next_types,produced,next_children) ->
 KnownStoreWidths.KnownStoreWidths.typed_known next_types (produced++known) next_store.
Proof.
 intros Pending Initial Ready Typed Memories Step.
 have Kind:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRReplayRuntimeChecks.CSRReplayRuntimeChecks.actual_pending_kinds Pending.
 have Member:=pending_member st Pending.
 destruct st as [|id typ|r|mem|inst|sink body|sink body|sink|c a b|c cond code]; cbn [CSRReplayRuntimeChecks.CSRReplayRuntimeChecks.action_kind] in Kind; try discriminate.
 - have [Latency Fields]:=CSRReplayRuntimeChecks.CSRReplayRuntimeChecks.memory_initial_fields mem Member.
   have Check : CSRReplayStaticMemoryAction.CSRReplayStaticMemoryAction.checked_reader_types mem types = true.
   { unfold CSRReplayStaticMemoryAction.CSRReplayStaticMemoryAction.checked_reader_types.
     rewrite Latency eqxx. apply CSRReplayRuntimeChecks.CSRReplayRuntimeChecks.all_from_members. intros port Port.
     have [En [Addr Data]]:=Fields port Port.
     rewrite (Initial _ _ En) (Initial _ _ Addr) (Initial _ _ Data) !eqxx. reflexivity. }
   have Memory : List.In (@Smem VarOrder.T mem) NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements.
   { rewrite <- NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.all_actual_memories. apply List.filter_In. split; [exact Member|reflexivity]. }
   have [loaded [Load LoadedTyped]]:=CSRReplayStaticMemoryAction.CSRReplayStaticMemoryAction.actual_memory_action_success choices phase path modules memories reads child mem types known store children Memory Check Ready Typed (Memories mem Memory).
   rewrite Load in Step. injection Step as Stores Types Produced Children. subst next_store next_types produced next_children. exact LoadedTyped.
 - exact (KnownStoreWidths.KnownStoreWidths.node_preserves choices phase path modules memories reads child sink body types known store children next_store next_types produced next_children Typed Step).
 - exact (KnownStoreWidths.KnownStoreWidths.connection_preserves choices phase path modules memories reads child sink body types known store children next_store next_types produced next_children Typed Step).
 - exact (KnownStoreWidths.KnownStoreWidths.invalid_preserves choices phase path modules memories reads child sink types known store children next_store next_types produced next_children Typed Step).
Qed.
Lemma history_typed choices phase path modules memories reads child todo known store types children executed final_store final_types final_known final_children :
 CSRReplayStaticAction.CSRReplayStaticAction.memories_typed memories ->
 LoFormalNodeEquations.LoFormalNodeEquations.settlement_history choices phase path modules memories reads child todo known store types children executed final_store final_types final_known final_children ->
 List.incl todo (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) ->
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types types ->
 KnownStoreWidths.KnownStoreWidths.typed_known types known store ->
 KnownStoreWidths.KnownStoreWidths.typed_known final_types final_known final_store.
Proof.
 intros Memories History. induction History as [known store types children|todo known store types children chosen rest next_store next_types produced next_children executed final_store final_types final_known final_children Pick Step History IH]; intros Included Initial Typed; first exact Typed.
 have Order:=LoFormalNodeEquations.LoFormalNodeEquations.choose_action_permutation todo known chosen rest Pick.
 have Chosen : List.In chosen (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts).
 { apply Included. eapply Permutation_in; [apply Permutation_sym; exact Order|left; reflexivity]. }
 have Rest : List.incl rest (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts).
 { intros st Member. apply Included. eapply Permutation_in; [apply Permutation_sym; exact Order|right; exact Member]. }
 have Ready:=LoFormalNodeEquations.LoFormalNodeEquations.choose_action_ready todo known chosen rest Pick.
 have NextTyped:=actual_action_typed choices phase path modules memories reads child chosen store types known children next_store next_types produced next_children Chosen Initial Ready Typed Memories Step.
 have NextInitial:=CSRReplayInitialTypeInvariant.CSRReplayInitialTypeInvariant.actual_action_preserves_initial_types choices phase path modules memories reads child chosen store types children next_store next_types produced next_children (pending_member chosen Chosen) Initial Step.
 exact (IH Rest NextInitial NextTyped).
Qed.
Theorem actual_settlement_typed choices phase path modules memories reads child fuel known store types children final_store final_types final_known final_children :
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types types ->
 KnownStoreWidths.KnownStoreWidths.typed_known types known store ->
 CSRReplayStaticAction.CSRReplayStaticAction.memories_typed memories ->
 LoFormalCircuit.LoFormalCircuit.settle choices phase path modules memories reads child fuel (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) known store types children = Some (final_store,final_types,final_known,final_children) ->
 KnownStoreWidths.KnownStoreWidths.typed_known final_types final_known final_store.
Proof.
 intros Initial Typed Memories Run.
 have [executed History]:=LoFormalNodeEquations.LoFormalNodeEquations.successful_settle_history choices phase path modules memories reads child fuel _ known store types children final_store final_types final_known final_children Run.
 exact (history_typed choices phase path modules memories reads child _ known store types children executed final_store final_types final_known final_children Memories History (List.incl_refl _) Initial Typed).
Qed.
Print Assumptions actual_settlement_typed.
End CSRReplaySettlementWidths.
