From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerRowsExact CheckerSnapshot CheckerWiring CheckerRoutes
 TLBExecution ActualEdgeSnapshot RFPortObservation EventInterruptRegisters EventInterruptCone EventInterruptHistory.
Module EventInterruptRunScope.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 LoRunPrefixSamples.LoRunPrefixSamples ProtocolRun
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
(* Only the source of the finally observed report is constrained. Its
   selected IRQ code may be zero even when interrupt bits are present. *)
Definition safe_history (stores:seq Store.t) :=
 match stores with _::_::source::_ => EventInterruptCone.EventInterruptCone.safe_capture source | _ => true end.
Definition supported choices inputs result :=
 forall initial stores state, initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result) = Some state ->
 enabled event_intrNO choices (R.observation_phase inputs) state -> safe_history stores = true.
Lemma row_in : List.In event_intrNO rows.
Proof. unfold rows. do 3 right. by left. Qed.
Lemma route_in : List.In route_event_intrNO routes.
Proof. unfold routes. do 3 right. by left. Qed.
Section Prefix.
Variables (choices:F.invalid_choices) (initSample:C.sample) (initial:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] initSample true = Some initial.
Lemma captures xs states stores : RFObservation.logged choices initial xs states stores ->
 forall source,List.In source stores ->
 is_zero (EventInterruptHistory.EventInterruptHistory.emitted source) =
 EventInterruptCone.EventInterruptCone.safe_capture source.
Proof.
 move=> Log. induction Log as [|prefix previous past input final state Prior IH Eval Root];move=> source Member.
 - destruct Member.
 destruct Member as [Equal|Member].
 - subst source. have [v _]:=successful_edge_view _ _ _ _ _ Eval.
   rewrite (view_root v) in Root. have Same:=Some_inj Root. subst state.
   have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
   have [Width Zero]:=EventInterruptCone.EventInterruptCone.input Snap.
   rewrite /EventInterruptHistory.EventInterruptHistory.emitted (fit_at_width 4 _ Width).
   exact Zero.
 exact (IH _ Member).
Qed.
Lemma observed_zero xs states stores state : RFObservation.logged choices initial xs states stores ->
 C.state_at [::] states = Some state ->
 is_zero (Store.acc 76620%num (C.current_values state)) = safe_history stores.
Proof.
 move=> Log Root.
 have Value:=EventInterruptHistory.EventInterruptHistory.observed choices initSample initial Init xs states stores state Log Root.
 have Seen:=captures _ _ _ Log.
 rewrite Value.
 destruct stores as [|u [|w [|v past]]];try reflexivity.
 exact (Seen v ltac:(right;right;by left)).
Qed.
End Prefix.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma source_width : size (Store.acc 76934%num s) = 64.
Proof.
 have [Ty Value]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _
  (EventInterruptCone.EventInterruptCone.member lo_module_0_stmt_22555
   ltac:(unfold EventInterruptCone.EventInterruptCone.statements;do 10 right;by left))) Logic.eq_refl.
 have RegType:=wire snap _ _ EventInterruptCone.EventInterruptCone.t76620.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite RegType in Value.
 by rewrite Value fit_uint_low size_low.
Qed.
Theorem local_iff initSample initial xs stores :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] initSample true = Some initial ->
 RFObservation.logged choices initial xs states stores ->
 (property event_intrNO choices phase states <->
  (enabled event_intrNO choices phase state -> safe_history stores = true)).
Proof.
 move=> Init Log.
 have Checked:=N.all_list_member _ _ _ _ all_routes_checked route_in.
 have [Left Right]:=routed_operands snap route_event_intrNO Checked.
 change (Store.acc (lhs event_intrNO) s = C.fit (Fuint 64) (Store.acc 76934%num s)) in Left.
 change (Store.acc (rhs event_intrNO) s = C.fit (Fuint 64) (Store.acc 13845%num s)) in Right.
 have LW:size (Store.acc (lhs event_intrNO) s) = width event_intrNO.
 { by rewrite Left fit_uint_low size_low. }
 have RW:size (Store.acc (rhs event_intrNO) s) = width event_intrNO.
 { by rewrite Right fit_uint_low size_low. }
 have History:=EventInterruptHistory.EventInterruptHistory.observed choices initSample initial Init xs states stores state Log (S.root snap).
 have Width:size (Store.acc 76620%num s) = 4.
 { by rewrite History EventInterruptHistory.EventInterruptHistory.delivered_size. }
 have Zero:=observed_zero choices initSample initial Init xs states stores state Log (S.root snap).
 have Pad:=EventInterruptCone.EventInterruptCone.dut_zero snap Width.
 have Selected:is_zero (Store.acc 76934%num s) = safe_history stores := Logic.eq_trans Pad Zero.
 have Scalar:(Store.acc (lhs event_intrNO) s = Store.acc (rhs event_intrNO) s <-> safe_history stores = true).
 { rewrite Left Right (EventInterruptCone.EventInterruptCone.reference_zero snap)
    (fit_at_width 64 (Store.acc 76934%num s) source_width).
   change (Store.acc 76934%num s = zeros 64 <-> safe_history stores = true).
   split.
   - move=> Equal.
     exact (Logic.eq_trans (Logic.eq_sym Selected)
      (Logic.eq_trans (f_equal is_zero Equal) (zeros_is_zero 64))).
   - move=> Safe. have Null:=Logic.eq_trans Selected Safe.
     have Equal:=is_zero_zeros Null. by rewrite source_width in Equal. }
 refine (iff_trans (CheckerRowsExact.CheckerRowsExact.property_iff snap event_intrNO row_in LW RW) _).
 split.
 - move=> Check On. exact (proj1 Scalar (Check On)).
 move=> Safe On. exact (proj2 Scalar (Safe On)).
Qed.
End Runtime.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs = Some result.
Theorem run_iff :
 lo_assert_backend_wbu_checker_checker_assert_78_9 choices (R.observation_phase inputs) (C.final_state result) <->
 supported choices inputs result.
Proof.
 have [state [te Snap]]:=S.observed _ _ _ Run.
 split.
 - move=> Check initial stores actual Init Log Root.
   rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst actual.
   exact (proj1 (local_iff Snap _ _ _ _ Init Log) Check).
 move=> Scope.
 have [r [stores [At [[initial [Init Log]] _]]]]:=RFObservation.generated_observation _ _ _ Run.
 exact (proj2 (local_iff Snap _ _ _ _ Init Log) (Scope _ _ _ Init Log (S.root Snap))).
Qed.
Theorem assertion9 : supported choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_78_9 choices (R.observation_phase inputs) (C.final_state result).
Proof. exact (proj2 run_iff). Qed.
End Run.
End EventInterruptRunScope.
Print Assumptions EventInterruptRunScope.run_iff.
Print Assumptions EventInterruptRunScope.assertion9.
