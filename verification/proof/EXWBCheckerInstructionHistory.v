From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 EXWBCheckerTokenStep EXWBCheckerTokenHistory EXWBCheckerTokenOrder
 EXWBCheckerOrderedHistory DUTIssueInstructionHold WBUInstructionContract
 GeneralCommitObservation ALUWritebackPipelineContracts.

Module EXWBCheckerInstructionHistory.



Local Opaque lo_module_0 lo_module_0_ports lo_module_0_stmts firrtl.LoFormalCircuit.LoFormalCircuit.eval_module.

Definition checker_word (word:bits) : bits :=
 firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (firrtl.LoCircuit.LoCircuit.fit (Fuint 32)
   (extract 31 0 (firrtl.LoCircuit.LoCircuit.fit (Fuint 64) word)))).

(* Each identity denotes the instruction observed at its real issue edge.
   Invalid slots place no restriction on the physical payload registers. *)
Definition instruction_correspondence (s:Store.t)
 (t:EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens) (origin:nat -> bits) : Prop :=
 (forall id, EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token t = Some id ->
   Store.acc (7678%num) s = firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (origin id)) /\
 (forall id, EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token t = Some id ->
   Store.acc (7920%num) s = firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (origin id)) /\
 (forall id, EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token t = Some id ->
   Store.acc (9773%num) s = checker_word (origin id)).

Definition record_issue k (s:Store.t) (origin:nat -> bits) id :=
 if is_zero (Store.acc (8324%num) s) then origin id
 else if Nat.eqb id k then Store.acc (8378%num) s else origin id.

(* This certificate prevents the existential payload map from being chosen
   independently at the final state: every entry is recorded from its real
   issue-cycle observation, along the same evaluated execution. *)
Inductive origin_history (choices:firrtl.LoFormalExpr.LoFormalExpr.invalid_choices) :
 nat -> firrtl.LoCircuit.LoCircuit.circuit_state -> EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens ->
 (nat -> bits) -> Prop :=
| origin_first : forall initial_inputs initial k inputs states
    (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k) initial inputs states),
    firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::]
      initial_inputs true = Some initial ->
    firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k) 1 [::lo_module_0] (0%num) [::]
      initial inputs false = Some states ->
    origin_history choices k states
      EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens (fun _ => [::])
| origin_next : forall k older i0 s0 i1 s1 t origin
    (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k) older i0 s0)
    (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1) s0 i1 s1),
    origin_history choices k s0 t origin ->
    firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1) 1 [::lo_module_0] (0%num) [::]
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
 record_issue k s origin k = Store.acc (8378%num) s.
Proof. intro Capture. unfold record_issue. by rewrite Capture Nat.eqb_refl. Qed.

Theorem advance_instruction_correspondence choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 k last t origin :
 EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.token_order k last t ->
 instruction_correspondence (ActualRegisterLane.ActualRegisterLane.lane_store v0) t origin ->
 instruction_correspondence (ActualRegisterLane.ActualRegisterLane.lane_store v1)
   (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k
     (ActualRegisterLane.ActualRegisterLane.lane_store v0) t)
   (record_issue k (ActualRegisterLane.ActualRegisterLane.lane_store v0) origin).
Proof.
 intros [_ [EXBound [WBBound _]]] [EX [WB Checker]].
 have EXNext := DUTIssueInstructionHold.DUTIssueInstructionHold.issue_instruction_transition_two_views
   choices p0 p1 older i0 s0 i1 s1 v0 v1.
 have WBNext := WBUInstructionContract.WBUInstructionContract.wbu_instruction_two_views
   choices p0 p1 older i0 s0 i1 s1 v0 v1.
 have CheckerNext := reference_instruction_two_views_general
   choices p0 p1 older i0 s0 i1 s1 v0 v1.
 unfold instruction_correspondence, EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens.
 cbn [EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token
   EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token
   EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token].
 split.
 - intros id.
   case: (is_zero (Store.acc (1297%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))); last discriminate.
   case: (is_zero (Store.acc (8381%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))); last discriminate.
   case Capture: (is_zero (Store.acc (8324%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))).
   + case: (is_zero (Store.acc (8256%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))); last discriminate.
     intro Slot. rewrite EXNext Capture (EX id Slot).
     rewrite (record_issue_old k _ origin _ id EXBound Slot).
     exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
   + move=> [= <-]. by rewrite EXNext Capture (record_issue_new k _ origin Capture).
 - split.
   + intros id.
     case: (is_zero (Store.acc (1297%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))); last discriminate.
     case: (is_zero (Store.acc (8320%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))); last discriminate.
     case Capture: (is_zero (Store.acc (8256%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))); first discriminate.
     intro Slot. rewrite (WBNext Capture) (EX id Slot).
     rewrite (record_issue_old k _ origin _ id EXBound Slot).
     exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
   + intros id.
     case: (is_zero (Store.acc (7922%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))); last discriminate.
     intro Slot. rewrite CheckerNext (WB id Slot).
     rewrite (record_issue_old k _ origin _ id WBBound Slot).
     unfold checker_word.
     by rewrite !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.

(* The map is constructed by induction over actual evaluations. No caller
   supplies a payload relation or an abstract step-preservation assumption. *)
Theorem token_history_instructions choices k states tokens :
 EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.token_history choices k states tokens ->
 exists state origin, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 origin_history choices k states tokens origin /\
 instruction_correspondence (firrtl.LoCircuit.LoCircuit.current_values state) tokens origin.
Proof.
 intro History.
 induction History as
   [initial_inputs initial k inputs states view Initialize Evaluate
   |k older i0 s0 i1 s1 t v0 v1 History IH Evaluate].
 - exists (ActualFlatEdgeView.ActualFlatEdgeView.view_state view), (fun _ => [::]).
   split; first exact (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   split; first exact (origin_first choices initial_inputs initial k inputs states view Initialize Evaluate).
   unfold instruction_correspondence, EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens.
   cbn. repeat split; intros; discriminate.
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
   exact (advance_instruction_correspondence choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k) (firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)
     older i0 s0 i1 s1 v0 v1 k last t origin Order Correspondence).
Qed.

Theorem execute_nonempty_samples_instruction_correspondence
 choices initial_inputs initial k sample samples final :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::]
   initial_inputs true = Some initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::lo_module_0] (0%num) (sample::samples) initial = Some final ->
 exists cycle tokens state origin,
 EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.token_history choices cycle final tokens /\
 firrtl.LoCircuit.LoCircuit.state_at [::] final = Some state /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity (firrtl.LoCircuit.LoCircuit.current_values state) tokens /\
 origin_history choices cycle final tokens origin /\
 instruction_correspondence (firrtl.LoCircuit.LoCircuit.current_values state) tokens origin.
Proof.
 intros Initialize Run.
 destruct (EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.execute_nonempty_samples_tokens
   choices initial_inputs initial k sample samples final Initialize Run)
   as [cycle [tokens [state [History [Root Valid]]]]].
 destruct (token_history_instructions choices cycle final tokens History)
   as [payload_state [origin [PayloadRoot [Origin Payload]]]].
 have Same : payload_state = state.
 { rewrite Root in PayloadRoot. symmetry. exact (Some_inj PayloadRoot). }
 subst payload_state. exists cycle, tokens, state, origin.
 exact (conj History (conj Root (conj Valid (conj Origin Payload)))).
Qed.

Print Assumptions execute_nonempty_samples_instruction_correspondence.
Print Assumptions advance_instruction_correspondence.
Print Assumptions token_history_instructions.
End EXWBCheckerInstructionHistory.
