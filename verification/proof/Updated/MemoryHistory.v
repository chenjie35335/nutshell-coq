From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import UpdatedStatic PrefixInvariant RegisterEdge CheckerSnapshot CSRRegister
 X0Logic X0Derivation MemoryLane MemoryCertificate MemorySource MemoryObservation.
Module MemoryHistory.
Import X0Logic.X0Logic MemoryLane.MemoryLane MemoryCertificate.MemoryCertificate MemorySource.MemorySource.
(* On a decoded memory instruction, correlate the EXU packet two clocks
   earlier with the address alignment and page walk at observation. An
   inactive packet has no obligation. A synchronous fault is permitted
   only with a matching cause. Other instructions impose no constraint. *)
Definition correspondence ls mis page src dst :=
 forall r, List.In r ls ->
 ~~ is_zero (Store.acc (decoded r) dst) ->
 ~~ is_zero (Store.acc 75982%num src) ->
 foldr orb false (Store.acc 78530%num src) = false /\
 forall cause, nth false (Store.acc 78454%num src) cause ->
   (cause = mis /\ Store.acc (aligned r) dst = [::false]) \/
   (cause = page /\ ~~ is_zero (Store.acc (walking r) dst) /\
                    is_zero (Store.acc (walk_ok r) dst)).
Lemma cause_present (bs:bits) : foldr orb false bs -> exists n, nth false bs n.
Proof.
 elim: bs => [|b tl IH] //=. case: b; first by move=> _; exists 0.
 move=> H. have [n A] := IH H. by exists n.+1.
Qed.
Lemma classify ls mis page src dst :
 correspondence ls mis page src dst -> clean src = false -> blocked dst ls.
Proof.
 move=> Rel Dirty r M Dec. unfold clean in Dirty.
 have /norP [Active Rest] : ~~ (is_zero (Store.acc 75982%num src) ||
 (~~ foldr orb false (Store.acc 78454%num src) && ~~ foldr orb false (Store.acc 78530%num src))) by rewrite Dirty.
 have [Intr Codes] := Rel r M Dec Active. rewrite Intr andbT negbK in Rest.
 have [i Raised] := cause_present _ Rest.
 have [[_ A]|[_ B]] := Codes i Raised; [by left|by right].
Qed.
Definition scope total ls mis page dst (phase:F.formal_phase) states :=
 match phase with
 | F.Initial => True
 | F.Cycle k => k.+3 = total -> forall state,
   C.state_at [::] states = Some state -> correspondence ls mis page (C.current_values state) dst
 end.
Definition alignment choices inputs states ls mis page :=
 forall state, C.state_at [::] states = Some state ->
 LoFormalVerification.LoFormalVerification.assumptions_along generated_lo_circuit choices inputs
   (scope (LoFormalCircuit.LoFormalCircuit.input_count inputs) ls mis page (C.current_values state)).
Section History.
Variables (total:nat) (ls:seq lane) (dst:Store.t).
Definition safe v s := blocked dst ls \/ Store.acc v s = zeros 1.
Definition inv (n:nat) states :=
 exists state, C.state_at [::] states = Some state /\
 (n.+2 = total -> safe 76610%num (C.next_registers state)) /\
 (n.+1 = total -> safe 76611%num (C.next_registers state)) /\
 (n = total -> safe 76611%num (C.current_values state)).
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env.
Strategy -100 [nut_pending].
Lemma init choices sample states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 inv 0 states.
Proof.
 move=> Run. have [state [Root [start [initial [te [Init [Frame [_ Saved]]]]]]]] :=
   RegisterEdge.RegisterEdge.evaluated _ _ _ _ _ _ Run.
 have [_ A] := CSRRegister.CSRRegister.initialize_zero _ _ _ _ None _ _ _ _ _ _ _ _ _ _ _ capture I Init.
 have [B0 B1] := CSRRegister.CSRRegister.initialize_zero _ _ _ _ None _ _ _ _ _ _ _ _ _ _ _ delay I Init.
 change (C.next_registers state = initial) in Saved.
 exists state. split; first exact Root. rewrite Saved.
 split; first by move=> _; right. split; first by move=> _; right.
 move=> _. right. by rewrite (Frame _ (proj2 frame)).
Qed.

Lemma step choices mis page k previous sample states :
 inv k previous ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (F.Cycle k) 1 [::lo_module_0] (0%num)
   [::] previous sample false = Some states ->
 scope total ls mis page dst (F.Cycle k) states -> inv k.+1 states.
Proof.
 move=> [old [Old [A [B _]]]] Run Agree.
 have [state [Root [start [initial [te [Init [Frame [_ Edge]]]]]]]] :=
   RegisterEdge.RegisterEdge.evaluated _ _ _ _ _ _ Run.
 destruct Edge as [known [raw [Drives Fits]]].
 rewrite Old in Init.
 exists state. split; first exact Root. split.
 - move=> At. case Clean: (clean (C.current_values state)).
   + right. have [actual [env Snap]] := CheckerSnapshot.CheckerSnapshot.evaluated _ _ _ _ _ _ Run.
     have Same := CheckerSnapshot.CheckerSnapshot.root Snap.
     rewrite Root in Same. have Eq := Some_inj Same. subst actual.
     have Z0 := MemoryObservation.MemoryObservation.source_zero Snap Clean.
     exact (X0Derivation.X0Derivation.next_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       capture Drives Fits Logic.eq_refl (hold_zero te _ _ 76030%num Z0)).
   + left. exact (classify _ _ _ _ _ (Agree At state Root) Clean).
 - split.
   + move=> At. have [Fault|Held] := A At; first by left.
     have [Current _] := CSRRegister.CSRRegister.initialize_zero _ _ _ _ (Some old) _ _ _ _ _ _ _ _ _ _ _
       capture Held Init.
     have Z0 : at_zero (C.current_values state) 76610%num.
     { exists 1. by rewrite (Frame _ (proj1 frame)). }
     right. exact (X0Derivation.X0Derivation.next_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       delay Drives Fits Logic.eq_refl (hold_zero te _ _ 76030%num Z0)).
   + move=> At. have [Fault|Held] := B At; first by left.
     have [Current _] := CSRRegister.CSRRegister.initialize_zero _ _ _ _ (Some old) _ _ _ _ _ _ _ _ _ _ _
       delay Held Init.
     right. by rewrite (Frame _ (proj2 frame)).
Qed.
End History.

Theorem observed choices inputs result ls mis page state :
 generated_lo_run choices inputs = Some result ->
 alignment choices inputs (C.final_state result) ls mis page ->
 C.state_at [::] (C.final_state result) = Some state ->
 blocked (C.current_values state) ls \/ Store.acc 76611%num (C.current_values state) = zeros 1.
Proof.
 move=> Run Along Root.
 have [actual [At [_ [_ Value]]]] := PrefixInvariant.PrefixInvariant.run choices inputs result
   (scope _ _ _ _ _) (inv _ _ _)
   (init _ _ _ choices) (fun k previous sample states _ => step _ _ _ choices mis page k previous sample states)
   Run (Along state Root).
 rewrite Root in At. have Eq := Some_inj At. subst actual. exact (Value Logic.eq_refl).
Qed.
End MemoryHistory.
