From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import TLBExecution DUTFrontendPipelineBindings DUTFrontendPipelineFields DUTFrontendPipelineControl DUTFrontendPipelineControlView DUTFrontendPipelineInitial DUTFrontendPipelineBits DUTFrontendPipelineStep.
Module DUTFrontendPipelineHistory.
Definition origin := option (nat*Store.t).
Definition occupied (entry:origin) := match entry with Some _=>true|None=>false end.
Definition advance k store (entry:origin) :=
 if is_zero (Store.acc (1343%num) store) && is_zero (Store.acc (82722%num) store) then
 if is_zero (Store.acc (82683%num) store) then
 if is_zero (Store.acc (82725%num) store) then entry else None
 else Some (k,store) else None.
Definition control_advance k store reset flush capture consume (entry:origin) :=
 if reset || flush then None else if capture then Some (k,store) else if consume then None else entry.
Definition correspondence store (entry:origin) :=
 Store.acc (81529%num) store=[::occupied entry] /\
 forall id source,entry=Some(id,source) -> Store.acc (81527%num) store=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (82681%num) source).
Lemma singleton_zero b : is_zero [::b]=~~b.
Proof. destruct b; reflexivity. Qed.
Lemma advance_from_bits choices phase previous inputs states
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) old iv ready consume flush reset k entry :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.view_types view) (ActualRegisterLane.lane_store view) (DUTFrontendPipelineControl.DUTFrontendPipelineControl.frontier old iv ready consume flush) ->
 Store.acc (1343%num) (ActualRegisterLane.lane_store view)=[::reset] ->
 advance k (ActualRegisterLane.lane_store view) entry=control_advance k (ActualRegisterLane.lane_store view) reset flush (iv && ready) consume entry.
Proof.
 move=> Frontier Reset.
 have Flush:=DUTFrontendPipelineStep.DUTFrontendPipelineStep.field_fact _ _ _ (82722%num) (Fuint 1) [::flush] Frontier ltac:(cbn [DUTFrontendPipelineControl.DUTFrontendPipelineControl.frontier List.In];tauto).
 have Consume:=DUTFrontendPipelineStep.DUTFrontendPipelineStep.field_fact _ _ _ (82725%num) (Fuint 1) [::consume] Frontier ltac:(cbn [DUTFrontendPipelineControl.DUTFrontendPipelineControl.frontier List.In];tauto).
 have Capture:=DUTFrontendPipelineControl.DUTFrontendPipelineControl.control_value choices phase [::] _ _ old iv ready consume flush (82683%num) (Fuint 1) [::iv && ready]
 Frontier (DUTFrontendPipelineControlView.DUTFrontendPipelineControlView.actual_equations _ _ _ _ _ view) ltac:(cbn [DUTFrontendPipelineControl.DUTFrontendPipelineControl.targets List.In];tauto).
 unfold advance,control_advance. rewrite Reset (proj2 Flush) (proj2 Consume) (proj2 Capture) !singleton_zero.
 destruct reset,flush,iv,ready,consume; reflexivity.
Qed.
Inductive history (choices:LoFormalExpr.LoFormalExpr.invalid_choices) : nat -> LoCircuit.LoCircuit.circuit_state -> origin -> Prop :=
| first : forall initial_inputs initial k inputs states
 (view:ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::FixedNutCoreModel.lo_module_0] (0%num) [::] [::] initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle k) 1 [::FixedNutCoreModel.lo_module_0] (0%num) [::] initial inputs false=Some states ->
 history choices k states None
| next : forall k older i0 s0 i1 s1 entry
 (v0:ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k.+1) s0 i1 s1),
 history choices k s0 entry ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle k.+1) 1 [::FixedNutCoreModel.lo_module_0] (0%num) [::] s0 i1 false=Some s1 ->
 history choices k.+1 s1 (advance k (ActualRegisterLane.lane_store v0) entry).
Lemma advance_correspondence choices p0 p1 older i0 s0 i1 s1 k entry
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 correspondence (ActualRegisterLane.lane_store v0) entry -> correspondence (ActualRegisterLane.lane_store v1) (advance k (ActualRegisterLane.lane_store v0) entry).
Proof.
 move=> [Old Word].
 have [iv [ready [consume [flush [reset [Frontier Reset]]]]]]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.actual_frontier v0 (occupied entry) Old.
 have NextValid:=DUTFrontendPipelineStep.DUTFrontendPipelineStep.actual_next_valid v0 _ _ _ _ _ _ Frontier Reset.
 have NextWord:=DUTFrontendPipelineStep.DUTFrontendPipelineStep.actual_next_word v0 _ _ _ _ _ Frontier.
 have CarryValid:=ActualRegisterLane.lane_current_carry v1 (81529%num) 1 (1344%num) DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_prefix DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_suffix
 (ActualFlatEdgeView.view_state v0) (ActualFlatEdgeView.view_root v0) DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_split DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_after DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_pending_frame.
 have CarryWord:=ActualRegisterLane.lane_current_carry v1 (81527%num) 64 (1344%num) DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_decl_prefix DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_decl_suffix
 (ActualFlatEdgeView.view_state v0) (ActualFlatEdgeView.view_root v0) DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_decl_split DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_decl_after DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.word_pending_frame.
 rewrite NextValid in CarryValid. rewrite NextWord in CarryWord.
 rewrite (advance_from_bits _ _ _ _ _ v0 _ _ _ _ _ _ k entry Frontier Reset).
 unfold correspondence.
 destruct entry as [[old_id old_store]|]; destruct reset,flush,iv,ready,consume;
 cbn [control_advance occupied] in CarryValid,CarryWord |- *.
 all: split; [exact CarryValid|].
 all: move=> id source At; try discriminate At.
 all: try (inversion At; subst id source; exact CarryWord).
 all: rewrite CarryWord (Word id source At) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent; reflexivity.
Qed.
Theorem history_correspondence choices k states entry : history choices k states entry ->
 forall state,LoCircuit.LoCircuit.state_at [::] states=Some state -> correspondence (LoCircuit.LoCircuit.current_values state) entry.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate |
 k older i0 s0 i1 s1 entry v0 v1 History IH Evaluate]; move=> state Root.
 - have Same : state=ActualFlatEdgeView.view_state view.
   { have Other:=ActualFlatEdgeView.view_root view. rewrite Root in Other. exact (Some_inj Other). }
   subst state. split.
   + exact (DUTFrontendPipelineInitial.DUTFrontendPipelineInitial.first_valid_zero _ _ _ _ _ _ view Initialize).
   + intros id source At. discriminate At.
 - have Same : state=ActualFlatEdgeView.view_state v1.
   { have Other:=ActualFlatEdgeView.view_root v1. rewrite Root in Other. exact (Some_inj Other). }
   subst state. exact (advance_correspondence choices _ _ _ _ _ _ _ k entry v0 v1 (IH _ (ActualFlatEdgeView.view_root v0))).
Qed.
Print Assumptions history_correspondence.
End DUTFrontendPipelineHistory.
