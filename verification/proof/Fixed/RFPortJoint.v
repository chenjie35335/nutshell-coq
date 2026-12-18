From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortStorage.
Module RFJoint.
Import RFWriteback RFLaneEvent RFCommit.
Module A := RFArithmetic.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
(* Each instruction family supplies a control and input relation, proved
   once for every real prefix. The holding rule has no data premise. *)
Definition rule := entry -> Store.t -> Store.t -> seq Store.t -> Prop.
Definition proved (accept:rule) :=
 forall choices initial xs states e prev past phase sample final
   (v:edge_view choices phase states sample final),
 logged choices initial xs states (prev::past) ->
 accept e (lane_store v) prev past ->
 low 64 (Store.acc (reference_source e (lane_store v)) (lane_store v)) = source (latest (index e) (prev::past)).
Definition union (first second:rule) : rule :=
 fun e s prev past => first e s prev past \/ second e s prev past.
Lemma combine f g : proved f -> proved g -> proved (union f g).
Proof.
 move=> F G choices initial xs states e prev past phase sample final v Log [Ev|Ev].
 - exact (F _ _ _ _ e _ _ _ _ _ v Log Ev).
 - exact (G _ _ _ _ e _ _ _ _ _ v Log Ev).
Qed.

Inductive arithmetic e s prev past : Prop :=
 | alu f origin :
   List.In f A.families -> RFALU.alu (A.op f) ->
   selected e s = Some (A.out f) -> wrote (index e) prev = true ->
   owner past = Some origin ->
   Store.acc 8279%num prev = from_nat 3 0 ->
   Store.acc 76115%num origin = from_nat 7 (RFALU.function (A.op f)) ->
   A.operand (A.left_alias f) (A.left f) s = Store.acc 76117%num origin ->
   A.operand (A.right_alias f) (A.right f) s = Store.acc 76116%num origin ->
   arithmetic e s prev past
 | multiply f upper origin s3 s2 s1 first stalls rest :
   List.In f A.families -> A.op f = RFProduct.mode upper ->
   selected e s = Some (A.out f) -> wrote (index e) prev = true ->
   owner past = Some origin -> past = stalls ++ origin::s3::s2::s1::first::rest ->
   Store.acc 8279%num prev = from_nat 3 2 ->
   Store.acc 76045%num first = RFProduct.request upper ->
   Store.acc 76045%num origin = RFProduct.request upper ->
   A.operand (A.left_alias f) (A.left f) s = Store.acc 76047%num first ->
   A.operand (A.right_alias f) (A.right f) s = Store.acc 76046%num first ->
   arithmetic e s prev past.
Lemma from_commit choices initial xs states e s prev past :
 logged choices initial xs states (prev::past) ->
 transaction e s prev past -> step e s prev past.
Proof.
 move=> Log Op. have Values := recorded _ _ _ _ _ Log.
 have [Captured _] := captured_history _ _ _ _ _ Log.
 exact (step_from_transfer e _ _ _ (List.Forall_inv Values)
   (from_transaction e _ _ _ (proj1 Captured) Op)).
Qed.
Theorem arithmetic_proved : proved arithmetic.
Proof.
 move=> choices initial xs states e prev past phase sample final v Log Ev.
 apply (update (RFStorage.snapshot v) e (prev::past)).
 pose s := lane_store v.
 apply (from_commit _ _ _ _ e _ _ _ Log).
 destruct Ev as [f origin In Kind Sel Hit Own Unit Code X Y|
   f upper origin s3 s2 s1 first stalls rest M Op Sel Hit Owner Past Unit Start Finish X Y].
 - have Values := RFALU.results _ _ _ _ _ Log.
   exact (RFALU.from_operation e _ _ _ (List.Forall_inv_tail Values)
     (RFALU.write_event e s prev past f origin In Kind Sel Hit Own Unit Code X Y)).
 - have UnitEq : unit_for (A.op f) = MduLane by rewrite Op; destruct upper.
   apply (retire e _ _ _ f origin _ _ M Sel Hit Owner X Y).
   + rewrite UnitEq. exact Unit.
   + subst past. have [ys [st Valid]] := RFProduct.suffix _ _ _ _ _ Log (prev::stalls)
       (origin::s3::s2::s1::first::rest) Logic.eq_refl.
     rewrite UnitEq Op. exact (RFProduct.window _ _ _ _ _ _ _ _ _ _ _ Valid Start Finish).
Qed.
Definition before i (stores:seq Store.t) :=
 if stores is prev::past then prior i prev past else nseq 64 false.
Definition aligned_step (accept:rule) e s (stores:seq Store.t) :=
 match stores with
 | [::] => selected e s = None
 | prev::past => (selected e s = None /\ wrote (index e) prev = false) \/ accept e s prev past
 end.
Fixpoint controls accept e (stores:seq Store.t) : Prop :=
 match stores with
 | [::] => True
 | s::past => controls accept e past /\
   (is_zero (Store.acc 8544%num s) = true -> is_zero (Store.acc 10430%num s) = true ->
    aligned_step accept e s past)
 end.
Lemma update_from_controls accept (Valid:proved accept) e choices initial xs states stores phase sample final
 (v:edge_view choices phase states sample final) :
 logged choices initial xs states stores ->
 low 64 (Store.acc (state_reg e) (lane_store v)) = before (index e) stores ->
 aligned_step accept e (lane_store v) stores ->
 low 64 (Store.acc (reference_source e (lane_store v)) (lane_store v)) = source (latest (index e) stores).
Proof.
 move=> Log Prior Step. destruct stores as [|prev past].
 - rewrite ref_select Step. exact Prior.
 - destruct Step as [[No Idle]|Ev].
   + rewrite ref_select No local_write Idle. exact Prior.
   + exact (Valid _ _ _ _ e _ _ _ _ _ v Log Ev).
Qed.
Lemma lane_of_entry e : List.In e lanes ->
 exists p, List.In p DUTRFSharedMetadata.lanes /\ P.rf_index p = index e.
Proof.
 move=> In. have M : List.In (index e) (map P.rf_index DUTRFSharedMetadata.lanes).
 { rewrite DUTRFSharedMetadata.lanes_cover_nonzero_registers -indices. exact (List.in_map _ _ _ In). }
 apply List.in_map_iff in M as [p [Eq H]]. exists p. exact (conj H Eq).
Qed.
Lemma low_source who : low 64 (source who) = source who.
Proof. by rewrite -{1}(source_width who) low_size. Qed.
Lemma low_zero : low 64 (nseq 64 false) = nseq 64 false.
Proof. reflexivity. Qed.
(* Next state of the reference stores the same architectural image as
   the current DUT bank after a checked update, reset or resynchronization. *)
Theorem both_banks accept (Valid:proved accept) e choices initial input xs states st :
 List.In e lanes ->
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] input true = Some initial ->
 RFTrace.history choices initial xs states st ->
 exists stores, logged choices initial xs states stores /\
 C.state_at [::] states = Some st /\
 Store.acc (RFTrace.bank (index e)) (C.next_registers st) = source (latest (index e) stores) /\
 Store.acc (RFTrace.bank (index e)) (C.current_values st) = source (latest (index e) (behead stores)) /\
 (controls accept e stores ->
  low 64 (Store.acc (state_reg e) (C.next_registers st)) = before (index e) stores) /\
 (controls accept e (behead stores) -> aligned_step accept e (C.current_values st) (behead stores) ->
  low 64 (Store.acc (reference_source e (C.current_values st)) (C.current_values st)) =
  source (latest (index e) (behead stores))).
Proof.
 move=> In Init Trace.
 have [p [Member Index]] := lane_of_entry e In.
 have Id := RFTrace.bank_id p Member. rewrite Index in Id.
 induction Trace as [st Root Zero|prefix previous old sample states st Trace IH Eval Root Update].
 - have [r [H [Cur Next]]] := RFStorage.initial e choices input initial In Init.
   rewrite Root in H. have Eq := Some_inj H. subst r.
   exists [::]. split; first constructor. split; first exact Root. split.
   + rewrite -Id. exact (proj2 (Zero p Member)).
   + split; first (rewrite -Id; exact (proj1 (Zero p Member))). split.
     * move=> _. rewrite Next. exact low_zero.
     * move=> _ Idle. rewrite ref_select Idle Cur. exact low_zero.
 - have [past [Log [Old [Dut [_ [Stored _]]]]]] := IH.
   have [v _] := successful_edge_view _ _ _ _ _ Eval.
   have H := view_root v. rewrite Root in H. have Eq := Some_inj H. subst st.
   have [Carry Write] := Update p Member.
   rewrite Id Dut in Carry. rewrite Id Index Dut latest_step in Write.
   pose s := lane_store v.
   have Match : controls accept e past -> aligned_step accept e s past ->
     low 64 (Store.acc (reference_source e s) s) = source (latest (index e) past).
   { move=> Prev Active. apply (update_from_controls accept Valid e _ _ _ _ past _ _ _ v Log); last exact Active.
     rewrite (RFStorage.carry v e _ In Old). exact (Stored Prev). }
   exists (s::past). split.
   + exact (append choices initial prefix previous past sample states (view_state v) Log Eval Root).
   + split; first exact Root. split; first exact Write. split; first exact Carry. split; last exact Match.
     move=> [Prev Check]. rewrite (RFStorage.transition v e In).
     change (low 64 (if is_zero (Store.acc 8544%num s) then
       if is_zero (Store.acc 10430%num s) then low 64 (Store.acc (reference_source e s) s)
       else low 64 (Store.acc (RFTrace.bank (index e)) s) else nseq 64 false) =
       prior (index e) s past).
     rewrite /prior. destruct (is_zero (Store.acc 8544%num s)) eqn:Reset; last exact low_zero.
     destruct (is_zero (Store.acc 10430%num s)) eqn:Sync.
     * rewrite (Match Prev (Check Logic.eq_refl Logic.eq_refl)). exact (low_source _).
     * change (Store.acc (RFTrace.bank (index e)) s = source (latest (index e) past)) in Carry.
       by rewrite Carry !low_source.
Qed.
Local Notation observation := LoFormalCircuit.LoFormalCircuit.observation_phase.
Definition obligation accept e choices samples result :=
 forall st stores, C.state_at [::] (C.final_state result) = Some st ->
 actual_log choices samples result stores ->
 enabled (target (path e)) choices (observation samples) st ->
 controls accept e (behead stores) /\ aligned_step accept e (C.current_values st) (behead stores).
Theorem generated accept (Valid:proved accept) e choices samples result :
 List.In e lanes -> generated_lo_run choices samples = Some result ->
 obligation accept e choices samples result ->
 property (target (path e)) choices (observation samples) (C.final_state result).
Proof.
 move=> In Run Steps.
 have [initial [st [Init [Root [_ History]]]]] := RFTrace.generated_bank_history choices samples result Run.
 have [stores [Log [_ [_ [Current [_ Match]]]]]] := both_banks accept Valid e choices initial _ _ _ _ In Init History.
 have [state [te Snap]] := S.observed choices samples result Run.
 rewrite (S.root Snap) in Root. have Eq := Some_inj Root. subst st.
 apply (from_sources Snap (path e) (routed e In)).
 move=> On. have Actual : actual_log choices samples result stores.
 { exists initial. exact (conj Init Log). }
 have [Prior Final] := Steps state stores (S.root Snap) Actual On.
 have [_ [_ [Dut Size]]] := facts e In.
 rewrite Dut Size Current (P.fit_at_width _ _ (source_width _)) (effect Snap e In).
 exact (esym (Match Prior Final)).
Qed.
Definition supported choices samples result :=
 forall e, List.In e lanes -> obligation arithmetic e choices samples result.
End RFJoint.
Print Assumptions RFJoint.both_banks.
Print Assumptions RFJoint.generated.
From NutFixed Require Import RFPortIMC.
Module RFJointAssertions.
Theorem all_registers accept (Valid:RFJoint.proved accept) choices samples result :
 generated_lo_run choices samples = Some result ->
 (forall e, List.In e lanes -> RFJoint.obligation accept e choices samples result) ->
 RFIMC.nonzero_gprs choices samples result.
Proof.
 move=> Run Events.
 have Lane := fun e M => RFJoint.generated accept Valid e choices samples result M Run (Events e M).
 unfold RFIMC.nonzero_gprs.
 split; first exact (Lane lane_31 member_31).
 split; first exact (Lane lane_30 member_30).
 split; first exact (Lane lane_29 member_29).
 split; first exact (Lane lane_28 member_28).
 split; first exact (Lane lane_27 member_27).
 split; first exact (Lane lane_26 member_26).
 split; first exact (Lane lane_25 member_25).
 split; first exact (Lane lane_24 member_24).
 split; first exact (Lane lane_23 member_23).
 split; first exact (Lane lane_22 member_22).
 split; first exact (Lane lane_21 member_21).
 split; first exact (Lane lane_20 member_20).
 split; first exact (Lane lane_19 member_19).
 split; first exact (Lane lane_18 member_18).
 split; first exact (Lane lane_17 member_17).
 split; first exact (Lane lane_16 member_16).
 split; first exact (Lane lane_15 member_15).
 split; first exact (Lane lane_14 member_14).
 split; first exact (Lane lane_13 member_13).
 split; first exact (Lane lane_12 member_12).
 split; first exact (Lane lane_11 member_11).
 split; first exact (Lane lane_10 member_10).
 split; first exact (Lane lane_9 member_9).
 split; first exact (Lane lane_8 member_8).
 split; first exact (Lane lane_7 member_7).
 split; first exact (Lane lane_6 member_6).
 split; first exact (Lane lane_5 member_5).
 split; first exact (Lane lane_4 member_4).
 split; first exact (Lane lane_3 member_3).
 split; first exact (Lane lane_2 member_2).
 exact (Lane lane_1 member_1).
Qed.
Theorem generated_nonzero_gprs choices samples result :
 generated_lo_run choices samples = Some result ->
 RFJoint.supported choices samples result ->
 RFIMC.nonzero_gprs choices samples result.
Proof. exact (all_registers RFJoint.arithmetic RFJoint.arithmetic_proved choices samples result). Qed.
End RFJointAssertions.
Print Assumptions RFJointAssertions.generated_nonzero_gprs.
