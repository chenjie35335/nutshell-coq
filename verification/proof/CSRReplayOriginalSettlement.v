From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalExpr LoFormalExecutionFacts.
From NutProof Require NutCoreModel FastLoEvaluation FastLoSegments TypeFlowCertificates KnownStoreWidths CSRReplayMemoryControlTypes CSRReplayCompleteTypeWitness CSRReplayFullTypeAgreement CSRReplayRuntimeChecks CSRReplayRuntimeAgreement CSRReplayStaticAction CSRReplayInitialTypeInvariant CSRReplayReadyChoice CSRReplayReadyOrder CSRReplayChoiceFacts CSRReplayChoiceCoverage.
Module CSRReplayOriginalSettlement.
Local Opaque NutCoreModel.lo_module_0_stmts CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types FastLoSegments.indexed_choose.
Theorem original_settlement_total choices phase path modules memories reads child code order seed full fuel :
 CSRReplayCompleteTypeWitness.CSRReplayCompleteTypeWitness.complete_type_table full ->
 CSRReplayReadyOrder.CSRReplayReadyOrder.ready_order code order seed ->
 (forall id, List.In id order -> List.In (code id) (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts)) ->
 LoFormalExpr.LoFormalExpr.well_formed_choices choices ->
 CSRReplayStaticAction.CSRReplayStaticAction.memories_typed memories ->
 forall remaining known cache types store children,
 size remaining = fuel -> List.incl seed known -> List.incl remaining order ->
 (forall id, List.In id order -> ~ List.In id remaining -> List.incl (LoFormalExecutionFacts.LoFormalExecutionFacts.action_targets (code id)) known) ->
 FastLoEvaluation.known_cache_agrees known cache ->
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types types ->
 CSRReplayFullTypeAgreement.CSRReplayFullTypeAgreement.agree_known full types known ->
 KnownStoreWidths.KnownStoreWidths.typed_known types known store ->
 exists final_store final_types final_known,
 LoFormalCircuit.LoFormalCircuit.settle choices phase path modules memories reads child fuel (map code remaining) known store types children =
 Some (final_store,final_types,final_known,children).
Proof.
 move=>Full Order Actual Well Memories.
 induction fuel as [|fuel IH]; intros remaining known cache types store children Length Seed Included Covered Cache Initial Known Typed.
 - destruct remaining; last discriminate. exists store,types,known. reflexivity.
 - have Nonempty : remaining <> [::]. { intro Empty. subst remaining. discriminate. }
   have [chosen [rest Pick]]:=CSRReplayReadyChoice.CSRReplayReadyChoice.original_choice_available code order seed remaining known cache Order Seed Included Nonempty Covered Cache.
   have [Member [Selected [Short Members]]]:=CSRReplayChoiceFacts.CSRReplayChoiceFacts.chosen_facts code remaining cache chosen rest Pick.
   have Pending:=Actual chosen (Included chosen Member).
   have Ready : LoCircuit.LoCircuit.action_ready (code chosen) known = true.
   { rewrite <- (FastLoEvaluation.fast_action_ready_correct (code chosen) known cache Cache). exact Selected. }
   have [next_types [produced Check]]:=CSRReplayRuntimeChecks.CSRReplayRuntimeChecks.actual_ready_checked_action full types known (code chosen) Full Initial Known Pending Ready.
   have ModelMember : List.In (code chosen) NutCoreModel.lo_module_0_stmts.
   { unfold LoCircuit.LoCircuit.pending in Pending. apply List.filter_In in Pending. exact (proj1 Pending). }
   have [next_store [Step NextTyped]]:=CSRReplayStaticAction.CSRReplayStaticAction.checked_action_success choices phase path modules memories reads child (code chosen) types known store children next_types produced ModelMember Check Well Ready Typed Memories.
   have NextInitial:=CSRReplayInitialTypeInvariant.CSRReplayInitialTypeInvariant.actual_action_preserves_initial_types choices phase path modules memories reads child (code chosen) store types children next_store next_types produced children ModelMember Initial Step.
   have NextKnown:=CSRReplayRuntimeAgreement.CSRReplayRuntimeAgreement.actual_checked_agreement full types known (code chosen) next_types produced Full Initial Known Pending Ready Check.
   have Targets:=CSRReplayReadyOrder.CSRReplayReadyOrder.checked_action_targets (code chosen) types next_types produced Check.
   have [NextSeed [NextIncluded NextCovered]]:=CSRReplayChoiceCoverage.CSRReplayChoiceCoverage.after_choice code order seed remaining known cache chosen rest produced Pick Seed Included Covered Targets.
   have NextLength : size rest = fuel. { rewrite Short in Length. exact (Nat.succ_inj _ _ Length). }
   have [final_store [final_types [final_known Run]]]:=IH rest (produced++known) (FastLoEvaluation.extend_known_cache produced cache) next_types next_store children NextLength NextSeed NextIncluded NextCovered (FastLoEvaluation.extend_known_cache_correct produced known cache Cache) NextInitial NextKnown NextTyped.
   exists final_store,final_types,final_known.
   have ActualPick : LoCircuit.LoCircuit.choose_action (map code remaining) known = Some (code chosen,map code rest).
   { rewrite <- (FastLoEvaluation.fast_choose_action_correct (map code remaining) known cache Cache).
     rewrite FastLoSegments.indexed_choose_decode Pick. reflexivity. }
   destruct remaining as [|head tail]; first contradiction.
   change ((match LoCircuit.LoCircuit.choose_action (map code (head::tail)) known with
    | Some (selected,rest) => match LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child selected store types children with
      | Some (next_store,next_types,produced,next_children) => LoFormalCircuit.LoFormalCircuit.settle choices phase path modules memories reads child fuel rest (produced++known) next_store next_types next_children
      | None => None end
    | None => None end) = Some (final_store,final_types,final_known,children)).
   rewrite ActualPick Step. exact Run.
Qed.
Print Assumptions original_settlement_total.
End CSRReplayOriginalSettlement.
