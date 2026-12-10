From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require EXFunctionHistoryRaw RFPendingEffectHistory RFPendingEffectReplay.
Module RFIssueEffectHistory.
Theorem same_issue_history_effects choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 exists words events, RFPendingEffectHistory.RFPendingEffectHistory.history choices k states tokens words events /\
 forall id, words id=EXFunctionHistory.EXFunctionHistory.field_value (8378%num) (stores id).
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate |
 k older i0 s0 i1 s1 tokens stores v0 v1 History IH Evaluate].
 - exists (fun _=>[::]),[::]. split.
   + exact (RFPendingEffectHistory.RFPendingEffectHistory.first choices initial_inputs initial k inputs states view Initialize Evaluate).
   + intros id. reflexivity.
 - destruct IH as [words [events [Effects Projection]]].
   exists (EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.record_issue k (ActualRegisterLane.ActualRegisterLane.lane_store v0) words),
   (RFPendingEffect.RFPendingEffect.actual_effect v0 k tokens::events). split.
   + exact (RFPendingEffectHistory.RFPendingEffectHistory.advance choices k older i0 s0 i1 s1 tokens words events v0 v1 Effects Evaluate).
   + intros id. unfold EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.record_issue,EXFunctionHistory.EXFunctionHistory.record_issue.
     case: (is_zero (Store.acc (8324%num) (ActualRegisterLane.ActualRegisterLane.lane_store v0))); first exact (Projection id).
     case: (Nat.eqb id k); first reflexivity. exact (Projection id).
Qed.
Theorem same_issue_physical_replay choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 exists words events state,
 RFPendingEffectHistory.RFPendingEffectHistory.history choices k states tokens words events /\
 (forall id, words id=EXFunctionHistory.EXFunctionHistory.field_value (8378%num) (stores id)) /\
 LoCircuit.LoCircuit.state_at [::] states=Some state /\
 List.Forall RFPendingEffect.RFPendingEffect.physical_contract events /\ RFPendingEffectHistory.RFPendingEffectHistory.recorded_origins k words events /\
 List.Forall (fun e=>RFPendingEffect.RFPendingEffect.writes e=true -> exists id,RFPendingEffect.RFPendingEffect.effect_wb_token e=Some id) events /\
 forall p,List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 Store.acc (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (LoCircuit.LoCircuit.current_values state)=
 RFPendingEffectReplay.RFPendingEffectReplay.replay p events.
Proof.
 move=> History.
 have [words [events [Effects Projection]]]:=same_issue_history_effects _ _ _ _ _ History.
 have [state [Root Slots]]:=RFPendingEffectHistory.RFPendingEffectHistory.history_slots choices k states tokens words events Effects.
 exists words,events,state. split; first exact Effects. split; first exact Projection. split; first exact Root.
 split; first exact (RFPendingEffectHistory.RFPendingEffectHistory.physical _ _ _ _ _ _ Effects).
 split; first exact (RFPendingEffectHistory.RFPendingEffectHistory.events_keep_origins _ _ _ _ _ _ Effects).
 split; first exact (RFPendingEffectHistory.RFPendingEffectHistory.writes_owned _ _ _ _ _ _ Effects).
 move=> p Member.
 have [other [OtherRoot Value]]:=RFPendingEffectReplay.RFPendingEffectReplay.replay_bank p choices k states tokens words events Member Effects.
 rewrite Root in OtherRoot. have Same:=Some_inj OtherRoot. subst other. exact Value.
Qed.
Print Assumptions same_issue_history_effects.
Print Assumptions same_issue_physical_replay.
End RFIssueEffectHistory.
