From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require NutCoreModel TypeFlowCertificates CSRReplayTopoFrames CSRReplayMemoryControlTypes CSRReplayStaticAction CSRReplayCompleteTypeWitness CSRReplayFullTypeAgreement CSRReplayRuntimeChecks.
Module CSRReplayRuntimeAgreement.
Local Opaque NutCoreModel.lo_module_0_stmts CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types.
Theorem actual_checked_agreement full types known st next_types produced :
 CSRReplayCompleteTypeWitness.CSRReplayCompleteTypeWitness.complete_type_table full ->
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types types ->
 CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.agree_known full types known ->
 List.In st (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) ->
 LoCircuit.LoCircuit.action_ready st known = true ->
 CSRReplayStaticAction.CSRReplayStaticAction.checked_action st types = Some (next_types,produced) ->
 CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.agree_known full next_types (produced++known).
Proof.
 move=>[FullInitial [FullNodes FullPayloads]] Initial Known Pending Ready Check.
 have Member : List.In st NutCoreModel.lo_module_0_stmts.
 { unfold LoCircuit.LoCircuit.pending in Pending. apply List.filter_In in Pending. exact (proj1 Pending). }
 destruct st as [|id typ|reg|mem|inst|sink body|sink body|sink|condition yes no|clock condition code];
  cbn [CSRReplayStaticAction.CSRReplayStaticAction.checked_action] in Check; try discriminate.
 - case Reader:(CSRReplayStaticMemoryAction.CSRReplayStaticMemoryAction.checked_reader_types mem types) in Check; last discriminate.
   injection Check as Types Produced. subst next_types produced.
   apply CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.extend_known; first exact Known.
   move=>id Produced. unfold LoCircuit.LoCircuit.read_ids in Produced.
   apply List.in_map_iff in Produced. destruct Produced as [port [Equal Port]]. subst id.
   have [_ Fields]:=CSRReplayRuntimeChecks.CSRReplayRuntimeChecks.memory_initial_fields mem Member.
   have [_ [_ Data]]:=Fields port Port.
   rewrite (Initial _ _ Data) (FullInitial _ _ Data). reflexivity.
 - case Payload:(LoFormalExpr.LoFormalExpr.explicit_invalid_payload_types body types) in Check; last discriminate.
   injection Check as Types Produced. subst next_types produced.
   apply CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.add_node; first exact Known.
   rewrite (CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.ready_expression_type full types known body Known Ready).
   symmetry. exact (FullNodes sink body Member).
 - case Lookup:(TE.find sink types)=>[typ|] in Check; last discriminate.
   case Payload:(LoFormalExpr.LoFormalExpr.explicit_invalid_payload_types body types) in Check; last discriminate.
   injection Check as Types Produced. subst next_types produced.
   have [initial_typ [Found Explicit]]:=CSRReplayTopoFrames.CSRReplayTopoFrames.connection_initial_type sink body Member.
   rewrite CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.initial_type_tables_same in Found.
   apply CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.extend_known; first exact Known.
   move=>id [Equal|Impossible]; last contradiction. subst id.
   rewrite (Initial _ _ Found) (FullInitial _ _ Found). reflexivity.
 - case Lookup:(TE.find sink types)=>[typ|] in Check; last discriminate.
   case Explicit:(LoCircuit.LoCircuit.explicit typ) in Check; last discriminate.
   injection Check as Types Produced. subst next_types produced.
   have [initial_typ [Found Positive]]:=CSRReplayTopoFrames.CSRReplayTopoFrames.invalid_initial_type sink Member.
   rewrite CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.initial_type_tables_same in Found.
   apply CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.extend_known; first exact Known.
   move=>id [Equal|Impossible]; last contradiction. subst id.
   rewrite (Initial _ _ Found) (FullInitial _ _ Found). reflexivity.
Qed.
Print Assumptions actual_checked_agreement.
End CSRReplayRuntimeAgreement.
