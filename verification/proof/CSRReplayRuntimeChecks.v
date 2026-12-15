From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require NutCoreModel FastLoEvaluation TypeFlowCertificates NutCorePayloadObligations CSRReplayTopoFrames CSRReplayMemoryControlTypes CSRReplayStaticMemoryAction CSRReplayStaticAction CSRReplayCompleteTypeWitness CSRReplayFullTypeAgreement.
Module CSRReplayRuntimeChecks.
Definition action_kind (st : fstmt VarOrder.T) := match st with Snode _ _ | Sfcnct _ _ | Sinvalid _ | Smem _ => true | _ => false end.
Lemma actual_pending_kinds : all action_kind (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) = true.
Proof. rewrite <- FastLoEvaluation.fast_pending_correct. vm_compute. reflexivity. Qed.
Lemma all_from_members (A : Type) (P : A -> bool) xs :
 (forall x, List.In x xs -> P x = true) -> all P xs = true.
Proof.
 induction xs as [|head tail IH]; intro Members; first reflexivity.
 cbn. rewrite (Members head (or_introl Logic.eq_refl)). apply IH.
 move=>x Member. exact (Members x (or_intror Member)).
Qed.
Local Opaque NutCoreModel.lo_module_0_stmts
 CSRReplayTopoFrames.CSRReplayTopoFrames.initial_types CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types.
Lemma memory_initial_fields mem : List.In (@Smem VarOrder.T mem) NutCoreModel.lo_module_0_stmts ->
 read_latency mem = 0 /\ forall port, List.In port (reader mem) ->
 TE.find (en port) CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types = Some (Fuint 1) /\
 TE.find (addr port) CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types = Some (Fuint 1) /\
 TE.find (data port) CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types = Some (data_type mem).
Proof.
 move=>Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _
  CSRReplayTopoFrames.CSRReplayTopoFrames.actual_nonnode_declarations Member.
 change (((read_latency mem == 0) && LoCircuit.LoCircuit.explicit (data_type mem)) &&
  all (fun port => (TE.find (en port) CSRReplayTopoFrames.CSRReplayTopoFrames.initial_types == Some (Fuint 1)) &&
   (TE.find (addr port) CSRReplayTopoFrames.CSRReplayTopoFrames.initial_types == Some (Fuint 1)) &&
   (TE.find (data port) CSRReplayTopoFrames.CSRReplayTopoFrames.initial_types == Some (data_type mem))) (reader mem) = true) in Check.
 move/andP:Check=>[/andP[/eqP Latency _] Fields]. split; first exact Latency.
 move=>port Port.
 have F:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Fields Port.
 move/andP:F=>[/andP[/eqP En /eqP Addr] /eqP Data].
 rewrite CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.initial_type_tables_same in En Addr Data.
 exact (conj En (conj Addr Data)).
Qed.
Theorem actual_ready_checked_action full types known st :
 CSRReplayCompleteTypeWitness.CSRReplayCompleteTypeWitness.complete_type_table full ->
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types types ->
 CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.agree_known full types known ->
 List.In st (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) ->
 LoCircuit.LoCircuit.action_ready st known = true ->
 exists next_types produced, CSRReplayStaticAction.CSRReplayStaticAction.checked_action st types = Some (next_types,produced).
Proof.
 move=>[FullInitial [FullNodes FullPayloads]] Initial Known Pending Ready.
 have Kind:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ actual_pending_kinds Pending.
 have Member : List.In st NutCoreModel.lo_module_0_stmts.
 { unfold LoCircuit.LoCircuit.pending in Pending.
   apply List.filter_In in Pending. exact (proj1 Pending). }
 destruct st as [|id typ|reg|mem|inst|sink body|sink body|sink|condition yes no|clock condition code];
  cbn [action_kind] in Kind; try (discriminate Kind).
 - have [Latency Fields]:=memory_initial_fields mem Member.
   have Check : CSRReplayStaticMemoryAction.CSRReplayStaticMemoryAction.checked_reader_types mem types = true.
   { unfold CSRReplayStaticMemoryAction.CSRReplayStaticMemoryAction.checked_reader_types.
     rewrite Latency eqxx. apply all_from_members. move=>port Port.
     have [En [Addr Data]]:=Fields port Port.
     rewrite (Initial _ _ En) (Initial _ _ Addr) (Initial _ _ Data) !eqxx. reflexivity. }
   exists types,(LoCircuit.LoCircuit.read_ids mem).
   cbn [CSRReplayStaticAction.CSRReplayStaticAction.checked_action]. rewrite Check. reflexivity.
 - have Payload : LoFormalExpr.LoFormalExpr.explicit_invalid_payload_types body types = true.
   { rewrite (CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.ready_payload_types full types known body Known Ready).
     exact (FullPayloads sink body Member). }
   exists (TE.add sink (LoFirrtl.type_of_fexpr body types) types),[::sink].
   cbn [CSRReplayStaticAction.CSRReplayStaticAction.checked_action]. rewrite Payload. reflexivity.
 - have [typ [Found Explicit]]:=CSRReplayTopoFrames.CSRReplayTopoFrames.connection_initial_type sink body Member.
   rewrite CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.initial_type_tables_same in Found.
   have Lookup:=CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.positive_lookup _ _ _ _ Initial Found Explicit.
   have Payload:=NutCorePayloadObligations.NutCorePayloadObligations.actual_connection_explicit sink body types Member.
   exists types,[::sink]. cbn [CSRReplayStaticAction.CSRReplayStaticAction.checked_action]. rewrite Lookup Payload. reflexivity.
 - have [typ [Found Explicit]]:=CSRReplayTopoFrames.CSRReplayTopoFrames.invalid_initial_type sink Member.
   rewrite CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.initial_type_tables_same in Found.
   have Lookup:=CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.positive_lookup _ _ _ _ Initial Found Explicit.
   exists types,[::sink]. cbn [CSRReplayStaticAction.CSRReplayStaticAction.checked_action]. rewrite Lookup Explicit. reflexivity.
Qed.
Print Assumptions actual_pending_kinds.
Print Assumptions actual_ready_checked_action.
End CSRReplayRuntimeChecks.
