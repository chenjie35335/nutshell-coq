From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import UpdatedStatic RegisterEdge PrefixInvariant InterruptReport.

Module InterruptHistory.
Import InterruptReport.InterruptReport.
(* Only one source cycle can affect the observed number. At sample count
   total, the last cycle is total-1, and its report was captured at total-3.
   For traces shorter than three samples, the initialized registers suffice. *)
Definition scope total (phase:F.formal_phase) states :=
 match phase with
 | F.Initial => True
 | F.Cycle k => k.+3 = total -> forall state,
   C.state_at [::] states = Some state -> quiet (C.current_values state)
 end.
Definition no_report_at_source choices inputs :=
 LoFormalVerification.LoFormalVerification.assumptions_along generated_lo_circuit choices inputs
   (scope (R.input_count inputs)).
Definition inv (total n:nat) states :=
 exists state, C.state_at [::] states = Some state /\
   (n.+2 = total -> first (C.next_registers state)) /\
   (n.+1 = total -> second (C.next_registers state)) /\
   (n = total -> second (C.current_values state)).

Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending.
Strategy -100 [nut_pending].
Lemma init choices total sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 inv total 0 states.
Proof.
 move=> Run. have [state [Root [start [initial [te [Init [Frame [_ Saved]]]]]]]] :=
   RegisterEdge.RegisterEdge.evaluated _ _ _ _ _ _ Run.
 have [_ A] := B.initialize_zero _ _ _ _ None _ _ _ _ _ _ _ _ _ _ _ capture I Init.
 have [B0 B1] := B.initialize_zero _ _ _ _ None _ _ _ _ _ _ _ _ _ _ _ delay I Init.
 change (C.next_registers state = initial) in Saved.
 exists state. split; first exact Root. rewrite Saved.
 split; first by move=> _. split; first by move=> _.
 move=> _. unfold second. by rewrite (Frame _ (proj2 frame)).
Qed.

Lemma step choices total k previous sample states :
 inv total k previous ->
 R.eval_module choices (F.Cycle k) 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
 scope total (F.Cycle k) states -> inv total k.+1 states.
Proof.
 move=> [old [Old [A [B1 _]]]] Run Q.
 have [state [Root [start [initial [te [Init [Frame [Nodes Edge]]]]]]]] :=
   RegisterEdge.RegisterEdge.evaluated _ _ _ _ _ _ Run.
 destruct Edge as [known [raw [Drives Fits]]].
 rewrite Old in Init.
 exists state. split; first exact Root. split.
 - move=> At.
   have Member : List.In lo_module_0_stmt_21565 statements by left.
   have Eq := Nodes (76609%num) (@Emux VarOrder.T (@Eref VarOrder.T (77842%num))
     (@Eref VarOrder.T (77841%num)) (@Econst VarOrder.T (Fuint 1) [::false]))
     (pending _ Member).
   have Z0 := qualified_zero _ _ _ _ Eq (Q At state Root).
   exact (capture_edge _ _ _ _ _ _ _ _ Drives Fits Z0).
 - split.
   + move=> At.
     have [Current _] := B.initialize_zero _ _ _ _ (Some old) _ _ _ _ _ _ _ _ _ _ _
       capture (A At) Init.
     apply (B.next_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ delay Drives Fits Logic.eq_refl).
     change (Store.acc (76607%num) (C.current_values state) = zeros 4).
     by rewrite (Frame _ (proj1 frame)).
   + move=> At.
     have [Current _] := B.initialize_zero _ _ _ _ (Some old) _ _ _ _ _ _ _ _ _ _ _
       delay (B1 At) Init.
     unfold second. by rewrite (Frame _ (proj2 frame)).
Qed.

Theorem observed_second choices inputs result :
 generated_lo_run choices inputs = Some result -> no_report_at_source choices inputs ->
 exists state, C.state_at [::] (C.final_state result) = Some state /\
                second (C.current_values state).
Proof.
 move=> Run Along.
 have [state [Root [_ [_ Value]]]] := PrefixInvariant.PrefixInvariant.run choices inputs result
  (scope (R.input_count inputs)) (inv (R.input_count inputs))
  (init choices _) (fun k previous sample states _ => step choices _ k previous sample states) Run Along.
 exists state. exact (conj Root (Value Logic.eq_refl)).
Qed.
Print Assumptions observed_second.
End InterruptHistory.
