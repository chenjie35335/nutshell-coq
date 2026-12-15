From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples.
Module ProtocolRun.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Definition initial_run choices inputs initial :=
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::]
 (head (C.zero_sample lo_module_0_ports) (samples inputs)) true = Some initial.
Definition execute choices initial xs states :=
 R.execute_samples choices 0 [::lo_module_0] 0%num xs initial = Some states.
(* The only inspected handshake belongs to the edge immediately preceding
   observation. On a singleton trace no response protocol is required. *)
Definition supported (response_ok : Store.t -> Prop) choices inputs :=
 forall initial prefix sample states state,
 initial_run choices inputs initial ->
 samples inputs = rcons prefix sample ->
 prefix <> [::] ->
 execute choices initial prefix states ->
 C.state_at [::] states = Some state ->
 response_ok (C.current_values state).
Lemma split_last choices initial prefix sample states :
 execute choices initial (rcons prefix sample) states ->
 exists previous,
 execute choices initial prefix previous /\
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] previous sample false = Some states.
Proof.
 unfold execute. rewrite -cats1 R.execute_samples_append.
 case Prefix:(R.execute_samples choices 0 [::lo_module_0] 0%num prefix initial)=>[previous|];last discriminate.
 rewrite add0n. cbn [R.execute_samples].
 case Eval:(R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] previous sample false)=>[after|];last discriminate.
 move=> [= <-]. exists previous. split; [reflexivity|exact Eval].
Qed.
Theorem final_safe choices inputs result (response_ok recorded safe : Store.t -> Prop)
 (Init : forall initial, initial_run choices inputs initial ->
   exists state, C.state_at [::] initial = Some state /\
   safe (C.current_values state) /\ recorded (C.next_registers state))
 (Capture : forall phase previous sample states (view : edge_view choices phase previous sample states),
   response_ok (lane_store view) -> recorded (C.next_registers (view_state view)))
 (Observe : forall phase previous sample states (view : edge_view choices phase previous sample states) old,
   C.state_at [::] previous = Some old -> recorded (C.next_registers old) -> safe (lane_store view)) :
 generated_lo_run choices inputs = Some result ->
 supported response_ok choices inputs ->
 exists state, C.state_at [::] (C.final_state result) = Some state /\ safe (C.current_values state).
Proof.
 move=> Run Protocol.
 have [initial [Initial Execute]] := successful_run_exact_samples choices 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts inputs result x0_top_lookup Run.
 have [first [First [Start Zero]]] := Init initial Initial.
 change (execute choices initial (samples inputs) (C.final_state result)) in Execute.
 have Parts (ss : seq C.sample) : ss = [::] \/ exists prefix sample, ss = rcons prefix sample.
 { case: ss /lastP => [|xs x]; [by left|right; by exists xs,x]. }
 destruct (Parts (samples inputs)) as [Empty|[prefix [sample Hist]]].
 - rewrite Empty in Execute.
   change (Some initial = Some (C.final_state result)) in Execute.
   exists first. rewrite <- (Some_inj Execute). exact (conj First Start).
 - rewrite Hist in Execute. have [prior [Before Last]] := split_last _ _ _ _ _ Execute.
   have [view _] := successful_edge_view _ _ _ _ _ Last.
   exists (view_state view). split; first exact (view_root view).
   destruct (Parts prefix) as [Nil|[xs [x Eq]]].
   + rewrite Nil in Before.
     change (Some initial = Some prior) in Before.
     apply (Observe _ _ _ _ view first); last exact Zero.
     by rewrite <- (Some_inj Before).
   + have Nonempty : prefix <> [::].
     { rewrite Eq -cats1. destruct xs; discriminate. }
     have Law := fun state => Protocol initial prefix sample prior state Initial Hist Nonempty Before.
     rewrite Eq in Before.
     have [prev [_ Penultimate]] := split_last _ _ _ _ _ Before.
     have [old _] := successful_edge_view _ _ _ _ _ Penultimate.
     apply (Observe _ _ _ _ view (view_state old) (view_root old)).
     exact (Capture _ _ _ _ old (Law _ (view_root old))).
Qed.
End ProtocolRun.
