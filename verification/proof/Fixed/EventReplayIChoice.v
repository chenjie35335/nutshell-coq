From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith FMapPositive.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification
 LoFormalNodeEquations LoFormalSnapshots.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoRunObservation LoRootInstances X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic ResetExecution.

From NutFixed Require Import CheckerSnapshot CheckerRows CheckerWiring EventReplayInvalid.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts.
Module EventReplayIChoice.
Import CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples.
Definition source (i:nat):=match i with 0=>10433%num|1=>10432%num|_=>10431%num end.
Definition row (i:nat):=match i with 0=>11605%num|1=>11604%num|_=>11603%num end.
Definition word (choices:F.invalid_choices) phase i:=choices phase [::] (F.SinkSite (source i)) (Fuint 64).
Lemma routes i:chain S.table S.base regs 64 (row i) (source i)
 [::match i with 0=>91024 |1=>91025|_=>91026 end].
Proof. destruct i as [|[|k]];vm_compute;reflexivity. Qed.
Definition selected ss n v:=
 (n < size ss) && (match nth (@Sskip VarOrder.T) ss n with Sinvalid k=>k==v|_=>false end)
 && ~~KeyTrie.seen v (KeyTrie.collect (C.reg_ids ss)).
Lemma found ss n v:selected ss n v ->List.In (@Sinvalid VarOrder.T v) (C.pending ss).
Proof.
 move=> /andP[/andP[Bound Same] Absent].
 have H:=nth_list_member _ (@Sskip VarOrder.T) ss n Bound.
 destruct (nth (@Sskip VarOrder.T) ss n);try discriminate.
 have /eqP E:=Same. subst v.
 unfold C.pending. apply List.filter_In. split;first exact H.
 rewrite KeyTrie.seen_collect in Absent. exact Absent.
Qed.
Lemma members i:List.In (@Sinvalid VarOrder.T (source i)) nut_pending.
Proof.
 apply (found lo_module_0_stmts (match i with 0=>92080|1=>92081|_=>92082 end)).
 destruct i as [|[|k]];vm_compute;reflexivity.
Qed.
Lemma typed i:check_wire S.table S.base (source i) 64.
Proof. destruct i as [|[|k]];vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Definition values choices phase states:=forall state,C.state_at [::] states=Some state ->
 forall i,Store.acc (row i) (C.current_values state)=word choices phase i.
Strategy -100 [nut_initial_known nut_pending].
Lemma evaluated choices phase previous sample resetting states:
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample resetting=Some states ->
 values choices phase states.
Proof.
 move=> Run.
 have Valid:C.valid_sample lo_module_0_ports sample=true.
 { eapply successful_eval_valid_sample;[exact nutcore_top_lookup|exact Run]. }
 have Disjoint:=@targets_disjoint_valid_sample nut_pending lo_module_0_ports sample
   (C.reg_ids lo_module_0_stmts) nutcore_port_identifiers_unique Valid
   nut_pending_targets_disjoint_initial_known.
 have [state [Root Snapshot]]:=LoFormalSnapshots.LoFormalSnapshots.eval_module_settlement_snapshot
  choices phase 1 [::lo_module_0] 0%num [::] previous sample resetting states Run.
 destruct Snapshot as [ps [ss [s [rs [te [known [children [Actual [Initialize Settle]]]]]]]]].
 rewrite nutcore_top_lookup in Actual.
 have Eq:=Some_inj Actual.
 have P0:=f_equal (fun m:C.modul=>match m with FInmod _ ps _ | FExmod _ ps _=>ps end) Eq.
 have S0:=f_equal (fun m:C.modul=>match m with FInmod _ _ ss | FExmod _ _ ss=>ss end) Eq.
 cbn in P0,S0. subst ps ss.
 move=> st At i. rewrite Root in At. have Same:=Some_inj At. subst st.
 have /andP[/eqP Absent /eqP Width]:=typed i.
 have T:TE.find (source i) te=TE.find (source i) S.base.
 { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame;[exact Settle|exact (S.no_node _ Absent)]. }
 have Q:F.choose_value choices phase [::] (F.SinkSite (source i)) (TE.vtyp (source i) te)=
  Some (Store.acc (source i) (C.current_values state)).
 { eapply EventReplayInvalid.actual;[exact Settle|exact nut_pending_targets_nodup|exact Disjoint|exact (members i)]. }
 rewrite (S.find_type _ _ _ T) Width in Q.
 have [_ L]:=F.choose_value_width _ _ _ _ _ _ Q.
 change (size (Store.acc (source i) (C.current_values state)) = 64) in L.
 unfold F.choose_value in Q.
 case:(C.explicit _ && _) in Q;last discriminate.
 have [a [t Snap]]:=S.evaluated _ _ _ _ _ _ Run.
 have H:=S.root Snap. rewrite Root in H. have E:=Some_inj H. subst a.
 rewrite (path_value Snap _ _ _ _ (routes i)) (DUTAdd64Cone.dut_fit_at_width _ _ L).
 exact (Logic.eq_sym (Some_inj Q)).
Qed.
Theorem actual choices inputs result:generated_lo_run choices inputs=Some result ->
 values choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run. eapply (successful_run_observation choices 0%num [::lo_module_0] inputs result (values choices));
   last exact (ResetExecution.generated_run_original choices inputs result Run).
 move=> phase previous sample resetting states Evaluation.
 exact (evaluated _ _ _ _ _ _ Evaluation).
Qed.
Print Assumptions actual.
End EventReplayIChoice.
