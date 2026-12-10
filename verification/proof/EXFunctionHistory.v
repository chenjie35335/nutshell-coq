From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 EXWBCheckerTokenStep EXWBCheckerTokenHistory EXWBCheckerTokenOrder
 EXWBCheckerOrderedHistory DUTIssueControlHold EXWBCheckerInstructionHistory ALUWritebackPipelineContracts.

Module EXFunctionHistory.
Definition field_value identifier (entry:option Store.t) : bits :=
 match entry with Some store => Store.acc identifier store | None => [::] end.
Definition function_correspondence (s:Store.t)
 (t:EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens) (origin:nat -> option Store.t) : Prop :=
 forall id, EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token t = Some id ->
 Store.acc (41617%num) s = LoCircuit.LoCircuit.fit (Fuint 7) (field_value (8336%num) (origin id)).
Definition record_issue k (s:Store.t) (origin:nat -> option Store.t) id :=
 if is_zero (Store.acc (8324%num) s) then origin id
 else if Nat.eqb id k then Some s else origin id.
Inductive origin_history (choices:LoFormalExpr.LoFormalExpr.invalid_choices) :
 nat -> LoCircuit.LoCircuit.circuit_state -> EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens ->
 (nat -> option Store.t) -> Prop :=
| origin_first : forall initial_inputs initial k inputs states
    (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) initial inputs states),
    LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::]
      initial_inputs true = Some initial ->
    LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle k) 1 [::lo_module_0] (0%num) [::]
      initial inputs false = Some states ->
    origin_history choices k states
      EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens (fun _ => None)
| origin_next : forall k older i0 s0 i1 s1 t origin
    (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) older i0 s0)
    (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k.+1) s0 i1 s1),
    origin_history choices k s0 t origin ->
    LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle k.+1) 1 [::lo_module_0] (0%num) [::]
      s0 i1 false = Some s1 ->
    origin_history choices k.+1 s1
      (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k
        (ActualRegisterLane.ActualRegisterLane.lane_store v0) t)
      (record_issue k (ActualRegisterLane.ActualRegisterLane.lane_store v0) origin).

Lemma record_issue_old k s origin slot id :
 EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded k slot ->
 slot = Some id -> record_issue k s origin id = origin id.
Proof.
 intros Bound Slot. rewrite Slot in Bound.
 unfold EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.bounded in Bound.
 unfold record_issue. destruct (is_zero (Store.acc (8324%num) s)); first reflexivity.
 destruct (Nat.eqb id k) eqn:E; last reflexivity.
 apply Nat.eqb_eq in E. lia.
Qed.

Lemma record_issue_new k s origin :
 is_zero (Store.acc (8324%num) s) = false ->
 record_issue k s origin k = Some s.
Proof. intro Capture. unfold record_issue. by rewrite Capture Nat.eqb_refl. Qed.

Theorem advance_function_correspondence choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 k last t origin :
 EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.token_order k last t ->
 function_correspondence (ActualRegisterLane.ActualRegisterLane.lane_store v0) t origin ->
 function_correspondence (ActualRegisterLane.ActualRegisterLane.lane_store v1)
   (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k
     (ActualRegisterLane.ActualRegisterLane.lane_store v0) t)
   (record_issue k (ActualRegisterLane.ActualRegisterLane.lane_store v0) origin).
Proof.
 intros [_ [EXBound _]] Operands.
 have [Transition _] := DUTIssueControlHold.DUTIssueControlHold.issue_controls_transition_two_views
   choices p0 p1 older i0 s0 i1 s1 v0 v1.
 unfold function_correspondence, EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens.
 cbn [EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token].
 intros id.
 case: (is_zero (Store.acc (1297%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))); last discriminate.
 case: (is_zero (Store.acc (8381%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))); last discriminate.
 case Capture: (is_zero (Store.acc (8324%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))).
 - case: (is_zero (Store.acc (8256%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))); last discriminate.
   intro Slot. have Old := Operands id Slot.
   rewrite Transition Capture Old (record_issue_old k _ origin _ id EXBound Slot). reflexivity.
 - move=> [= <-]. rewrite Transition Capture (record_issue_new k _ origin Capture). reflexivity.
Qed.
Theorem token_history_functions choices k states tokens :
 EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.token_history choices k states tokens ->
 exists state origin, LoCircuit.LoCircuit.state_at [::] states = Some state /\
 origin_history choices k states tokens origin /\
 function_correspondence (LoCircuit.LoCircuit.current_values state) tokens origin.
Proof.
 intro History.
 induction History as
   [initial_inputs initial k inputs states view Initialize Evaluate
   |k older i0 s0 i1 s1 t v0 v1 History IH Evaluate].
 - exists (ActualFlatEdgeView.ActualFlatEdgeView.view_state view), (fun _ => None).
   split; first exact (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   split; first exact (origin_first choices initial_inputs initial k inputs states view Initialize Evaluate).
   unfold function_correspondence, EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens.
   cbn. intros; discriminate.
 - destruct IH as [state [origin [Root [Origin Correspondence]]]].
   have Same : state = ActualFlatEdgeView.ActualFlatEdgeView.view_state v0.
   { have Root0 := ActualFlatEdgeView.ActualFlatEdgeView.view_root v0.
     rewrite Root in Root0. exact (Some_inj Root0). }
   subst state.
   destruct (EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order
     choices k s0 t History) as [last Order].
   exists (ActualFlatEdgeView.ActualFlatEdgeView.view_state v1),
     (record_issue k (ActualRegisterLane.ActualRegisterLane.lane_store v0) origin).
   split; first exact (ActualFlatEdgeView.ActualFlatEdgeView.view_root v1).
   split; first exact (origin_next choices k older i0 s0 i1 s1 t origin v0 v1 Origin Evaluate).
   exact (advance_function_correspondence choices (LoFormalExpr.LoFormalExpr.Cycle k) (LoFormalExpr.LoFormalExpr.Cycle k.+1)
     older i0 s0 i1 s1 v0 v1 k last t origin Order Correspondence).
Qed.

Theorem execute_nonempty_samples_function_correspondence
 choices initial_inputs initial k sample samples final :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::]
   initial_inputs true = Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::lo_module_0] (0%num) (sample::samples) initial = Some final ->
 exists cycle tokens state origin,
 EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.token_history choices cycle final tokens /\
 LoCircuit.LoCircuit.state_at [::] final = Some state /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity (LoCircuit.LoCircuit.current_values state) tokens /\
 origin_history choices cycle final tokens origin /\
 function_correspondence (LoCircuit.LoCircuit.current_values state) tokens origin.
Proof.
 intros Initialize Run.
 destruct (EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.execute_nonempty_samples_tokens
   choices initial_inputs initial k sample samples final Initialize Run)
   as [cycle [tokens [state [History [Root Valid]]]]].
 destruct (token_history_functions choices cycle final tokens History)
   as [payload_state [origin [PayloadRoot [Origin Payload]]]].
 have Same : payload_state = state.
 { rewrite Root in PayloadRoot. symmetry. exact (Some_inj PayloadRoot). }
 subst payload_state. exists cycle, tokens, state, origin.
 exact (conj History (conj Root (conj Valid (conj Origin Payload)))).
Qed.

(* Both fields below come from the same actual recorded issue store. *)
Theorem history_instruction_projection choices k states tokens stores :
 origin_history choices k states tokens stores ->
 exists words,
 EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.origin_history choices k states tokens words /\
 forall id, words id = field_value (8378%num) (stores id).
Proof.
 intro History.
 induction History as
   [initial_inputs initial k inputs states view Initialize Evaluate
   |k older i0 s0 i1 s1 tokens stores v0 v1 History IH Evaluate].
 - exists (fun _ => [::]). split.
   + exact (EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.origin_first
       choices initial_inputs initial k inputs states view Initialize Evaluate).
   + reflexivity.
 - destruct IH as [words [Words Correspondence]].
   exists (EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.record_issue k
     (ActualRegisterLane.ActualRegisterLane.lane_store v0) words).
   split.
   + exact (EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.origin_next
       choices k older i0 s0 i1 s1 tokens words v0 v1 Words Evaluate).
   + intro id. unfold EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.record_issue, record_issue.
     destruct (is_zero (Store.acc (8324%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0)));
       first exact (Correspondence id).
     destruct (Nat.eqb id k); first reflexivity.
     exact (Correspondence id).
Qed.
Print Assumptions history_instruction_projection.

Print Assumptions execute_nonempty_samples_function_correspondence.
Print Assumptions advance_function_correspondence.
Print Assumptions token_history_functions.
End EXFunctionHistory.
