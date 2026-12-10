From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MscratchPendingEffect MisaPendingEffect MscratchJointEffectHistory EXWBCheckerInstructionHistory.
Module MisaJointEffectHistory.
Local Opaque lo_module_0 lo_module_0_ports lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
(* The effect list and origin map follow the SAME evaluated views and actual
 token transition. No final-state token map or CSR alignment is supplied. *)
Inductive history (choices:LoFormalExpr.LoFormalExpr.invalid_choices) : nat -> LoCircuit.LoCircuit.circuit_state -> NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens -> (nat -> bits) -> seq NutProof.MisaPendingEffect.MisaPendingEffect.effect -> Prop :=
| first : forall initial_inputs initial k inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] initial_inputs true = Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle k) 1 [::lo_module_0] (0%num) [::] initial inputs false = Some states ->
 history choices k states NutProof.EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens (fun _ => [::]) [::]
| advance : forall k older i0 s0 i1 s1 t origin events
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k.+1) s0 i1 s1),
 history choices k s0 t origin events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle k.+1) 1 [::lo_module_0] (0%num) [::] s0 i1 false = Some s1 ->
 history choices k.+1 s1 (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) t)
 (NutProof.EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.record_issue k (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) origin)
 (NutProof.MisaPendingEffect.MisaPendingEffect.actual_effect v0 k (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token t) (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token t) (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token t) :: events).
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module X:=MisaPendingEffect.MisaPendingEffect.
Module E:=MscratchPendingEffect.MscratchPendingEffect.
Module H:=MscratchJointEffectHistory.MscratchJointEffectHistory.
Module S:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module I:=EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.
Definition owner_word (effect:E.effect) : option nat*bits :=
 (E.effect_ex_token effect,E.effect_ex_instruction effect).
Theorem projects_common choices cycle states tokens origin events :
 history choices cycle states tokens origin events ->
 exists common_events, H.history choices cycle states tokens origin common_events /\
 map owner_word events=map owner_word common_events.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens origin events v0 v1 History IH Evaluate].
 - exists [::]. split; last reflexivity.
   exact (H.first choices initial_inputs initial k inputs states view Initialize Evaluate).
 - destruct IH as [common [Joint Keys]].
   exists (E.actual_effect v0 k (S.ex_token tokens) (S.wb_token tokens) (S.checker_token tokens)::common).
   split.
   + exact (H.advance choices k older i0 s0 i1 s1 tokens origin common v0 v1 Joint Evaluate).
   + cbn [map]. rewrite Keys. reflexivity.
Qed.
Theorem from_common choices cycle states tokens origin common :
 H.history choices cycle states tokens origin common ->
 exists events, history choices cycle states tokens origin events.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens origin common v0 v1 History IH Evaluate].
 - exists [::]. exact (first choices initial_inputs initial k inputs states view Initialize Evaluate).
 - destruct IH as [events Joint].
   exists (X.actual_effect v0 k (S.ex_token tokens) (S.wb_token tokens) (S.checker_token tokens)::events).
   exact (advance choices k older i0 s0 i1 s1 tokens origin events v0 v1 Joint Evaluate).
Qed.
Theorem delayed choices cycle states tokens origin events :
 history choices cycle states tokens origin events -> List.Forall X.delayed_contract events.
Proof.
 move=> History. induction History.
 - constructor.
 - constructor; last exact IHHistory. exact (X.actual_delayed v0 k (S.ex_token t) (S.wb_token t) (S.checker_token t)).
Qed.
Theorem payload choices cycle states tokens origin events :
 history choices cycle states tokens origin events ->
 exists state, C.state_at [::] states=Some state /\ I.instruction_correspondence (C.current_values state) tokens origin.
Proof.
 move=> History. have [common [Joint _]]:=projects_common choices cycle states tokens origin events History.
 exact (H.payload choices cycle states tokens origin common Joint).
Qed.
Theorem events_keep_origins choices cycle states tokens origin events :
 history choices cycle states tokens origin events ->
 forall effect, List.In effect events -> forall id, E.effect_ex_token effect=Some id ->
 Nat.lt id cycle /\ E.effect_ex_instruction effect=C.fit (Fuint 64) (origin id).
Proof.
 move=> History effect Member id Owner.
 have [common [Joint Keys]]:=projects_common choices cycle states tokens origin events History.
 have KeyMember:List.In (owner_word effect) (map owner_word common).
 { rewrite -Keys. apply List.in_map. exact Member. }
 apply List.in_map_iff in KeyMember. destruct KeyMember as [corresponding [Equal InCommon]].
 have Slot:=f_equal (@fst (option nat) bits) Equal.
 have Word:=f_equal (@snd (option nat) bits) Equal.
 change (E.effect_ex_token corresponding=E.effect_ex_token effect) in Slot.
 change (E.effect_ex_instruction corresponding=E.effect_ex_instruction effect) in Word.
 have CommonOwner:E.effect_ex_token corresponding=Some id by rewrite Slot Owner.
 have [Bound Origin]:=H.events_keep_origins choices cycle states tokens origin common Joint corresponding InCommon id CommonOwner.
 split; first exact Bound. by rewrite -Word Origin.
Qed.
Theorem execute_nonempty_samples_effects choices initial_inputs initial k sample samples final :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::lo_module_0] (0%num) (sample::samples) initial=Some final ->
 exists cycle tokens origin events, history choices cycle final tokens origin events.
Proof.
 move=> Initialize Execute.
 have [cycle [tokens [state [origin [common [Joint _]]]]]]:=
 H.execute_nonempty_samples_effects choices initial_inputs initial k sample samples final Initialize Execute.
 have [events Misa]:=from_common choices cycle final tokens origin common Joint.
 exists cycle,tokens,origin,events. exact Misa.
Qed.
Print Assumptions projects_common.
Print Assumptions from_common.
Print Assumptions events_keep_origins.
Print Assumptions execute_nonempty_samples_effects.
End MisaJointEffectHistory.
