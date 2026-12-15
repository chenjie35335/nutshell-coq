From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require FastLoEvaluation FastLoSegments CSRReplayStaticAction CSRReplayLinearSchedule.
Module CSRReplayReadyOrder.
Lemma list_in_mem (id : VarOrder.T) xs : List.In id xs -> id \in xs.
Proof.
 induction xs as [|head tail IH]; first contradiction.
 move=>[Equal|Member]; rewrite in_cons.
 - subst head. rewrite eqxx. reflexivity.
 - rewrite (IH Member) orbT. reflexivity.
Qed.
Lemma all_known_monotone keys before after : List.incl before after ->
 LoCircuit.LoCircuit.all_known keys before = true -> LoCircuit.LoCircuit.all_known keys after = true.
Proof.
 move=>Included. unfold LoCircuit.LoCircuit.all_known.
 induction keys as [|key keys IH]; first reflexivity.
 cbn. move/andP=>[Head Tail]. apply/andP. split; last exact (IH Tail).
 apply list_in_mem. apply Included.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ Head).
Qed.
Lemma action_ready_monotone st before after : List.incl before after ->
 LoCircuit.LoCircuit.action_ready st before = true -> LoCircuit.LoCircuit.action_ready st after = true.
Proof.
 move=>Included.
 destruct st as [|id typ|reg|mem|inst|sink body|sink body|sink|condition yes no|clock condition code];
 cbn [LoCircuit.LoCircuit.action_ready LoCircuit.LoCircuit.ready]; try discriminate; try reflexivity;
 try (exact (all_known_monotone _ _ _ Included)).
 unfold LoCircuit.LoCircuit.read_ready.
 case Latency:(read_latency mem == 0); last (move=>_;reflexivity).
 elim: (reader mem) => [|port rest IH] /=; first reflexivity.
 move/andP=>[Head Tail]. apply/andP. split.
 - exact (all_known_monotone [::addr port;en port;clk port] before after Included Head).
 - exact (IH Tail).
Qed.
Fixpoint ready_order (code : VarOrder.T -> fstmt VarOrder.T) ids seed : Prop := match ids with
 | [::] => True
 | id::rest => LoCircuit.LoCircuit.action_ready (code id) seed = true /\
   ready_order code rest (LoFormalExecutionFacts.LoFormalExecutionFacts.action_targets (code id) ++ seed)
 end.
Theorem ready_order_progress code ids : forall seed remaining known,
 ready_order code ids seed -> List.incl seed known -> List.incl remaining ids -> remaining <> [::] ->
 (forall id, List.In id ids -> ~ List.In id remaining ->
  List.incl (LoFormalExecutionFacts.LoFormalExecutionFacts.action_targets (code id)) known) ->
 exists id, List.In id remaining /\ LoCircuit.LoCircuit.action_ready (code id) known = true.
Proof.
 induction ids as [|head tail IH]; intros seed remaining known Ordered Seed Included Nonempty Covered.
 - destruct remaining as [|id rest]; first contradiction.
   have Impossible:=Included id (or_introl Logic.eq_refl). contradiction.
 - destruct Ordered as [Head Tail].
   case Present:(head \in remaining).
   + exists head. split; first exact (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ Present).
     exact (action_ready_monotone (code head) seed known Seed Head).
   + have Absent : ~ List.In head remaining.
     { move=>Member. have Bool:=list_in_mem head remaining Member. rewrite Present in Bool. discriminate. }
     have RestIncluded : List.incl remaining tail.
     { move=>id Member. destruct (Included id Member) as [Equal|InTail]; last exact InTail.
       subst id. exact (False_rect _ (Absent Member)). }
     have NewSeed : List.incl (LoFormalExecutionFacts.LoFormalExecutionFacts.action_targets (code head) ++ seed) known.
     { move=>id Member. apply List.in_app_or in Member. destruct Member as [Target|Old].
       - exact (Covered head (or_introl Logic.eq_refl) Absent id Target).
       - exact (Seed id Old). }
     apply (IH _ remaining known Tail NewSeed RestIncluded Nonempty).
     move=>id Member Missing. exact (Covered id (or_intror Member) Missing).
Qed.
Lemma checked_action_targets st types next_types produced :
 CSRReplayStaticAction.CSRReplayStaticAction.checked_action st types = Some (next_types,produced) ->
 produced = LoFormalExecutionFacts.LoFormalExecutionFacts.action_targets st.
Proof.
 destruct st; cbn [CSRReplayStaticAction.CSRReplayStaticAction.checked_action
  LoFormalExecutionFacts.LoFormalExecutionFacts.action_targets]; intro Run; try discriminate.
 all: repeat match type of Run with
 | context [match ?test with _ => _ end] => let TestName := fresh "Test" in destruct test eqn:TestName; try discriminate
 end.
 all: inversion Run; subst; reflexivity.
Qed.
Theorem linear_check_ready_order code ids : forall known types cache final_types final_known,
 FastLoEvaluation.known_cache_agrees known cache ->
 CSRReplayLinearSchedule.CSRReplayLinearSchedule.linear_check code ids known types cache = Some (final_types,final_known) ->
 ready_order code ids known.
Proof.
 induction ids as [|id ids IH]; intros known types cache final_types final_known Cache Run; first exact I.
 cbn [CSRReplayLinearSchedule.CSRReplayLinearSchedule.linear_check] in Run.
 case Ready:(FastLoEvaluation.fast_action_ready (code id) cache) in Run; last discriminate.
 case Action:(CSRReplayStaticAction.CSRReplayStaticAction.checked_action (code id) types)=>[[next_types produced]|] in Run; last discriminate.
 split.
 - rewrite <- (FastLoEvaluation.fast_action_ready_correct (code id) known cache Cache). exact Ready.
 - have Tail:=IH (produced ++ known) next_types (FastLoEvaluation.extend_known_cache produced cache) final_types final_known
    (FastLoEvaluation.extend_known_cache_correct produced known cache Cache) Run.
   rewrite (checked_action_targets _ _ _ _ Action) in Tail. exact Tail.
Qed.
Print Assumptions ready_order_progress.
Print Assumptions linear_check_ready_order.
End CSRReplayReadyOrder.
