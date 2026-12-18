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
From NutFixed Require Import PCRegisterCapture RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture.
Module RFCommit.
Import ActualFlatEdgeView ActualRegisterLane RFArithmetic RFLocalStep RFWriteback RFLaneEvent RFCapture.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary.
(* The source of a commit register can precede the writeback by several
   stalled cycles. All five registers share the real EX-to-WB capture. *)
Fixpoint owner (stores:seq Store.t) :=
 match stores with
 | [::] => None
 | s::rest => if is_zero (Store.acc 8856%num s) then owner rest else Some s
 end.
Definition current s past :=
 forall origin, owner past = Some origin ->
 forall l, Store.acc (reg l) s = C.fit (Fuint 64) (Store.acc (commit_port l) origin).
Fixpoint captured (stores:seq Store.t) : Prop :=
 match stores with
 | [::] => True
 | s::rest => current s rest /\ captured rest
 end.
Lemma held {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) l :
 is_zero (Store.acc 8856%num (lane_store view)) = true ->
 Store.acc (reg l) (C.next_registers (view_state view)) =
 C.fit (Fuint 64) (Store.acc (reg l) (lane_store view)).
Proof.
 exact (PCRegisterCapture.PCRegisterCapture.lane_disabled_hold view (reg l) 64 1298%num (capture_node l)
 8856%num (commit_port l) (decl_prefix l) (decl_suffix l) (drive_prefix l) (drive_suffix l)
 (decl_split l) (drive_split l) (reg_member l) (decl_before l) (decl_after l) (drive_after l)
 (capture_pending l) (field_type view _ _ (reg_field l)) (field_type view _ _ (commit_field l))).
Qed.
Lemma captured_history choices initial xs states stores :
 logged choices initial xs states stores ->
 captured stores /\
 forall origin, owner stores = Some origin ->
 exists st, C.state_at [::] states = Some st /\ forall l,
 Store.acc (reg l) (C.next_registers st) = C.fit (Fuint 64) (Store.acc (commit_port l) origin).
Proof.
 move=> Log. induction Log as [|prefix previous prior sample states st Log [Past IH] Eval Root].
 - split; first exact I. move=> origin. discriminate.
 - have [view _] := successful_edge_view _ _ _ _ _ Eval.
   rewrite (view_root view) in Root. have Eq := Some_inj Root. subst st.
   have Curr : current (lane_store view) prior.
   { move=> origin Owned l. have [old [Before Next]] := IH origin Owned.
     rewrite (lane_current_carry view (reg l) 64 1298%num (decl_prefix l) (decl_suffix l)
       old Before (decl_split l) (decl_after l) (pending_frame l)).
     exact (Next l). }
   split; first exact (conj Curr Past).
   move=> origin Owned. exists (view_state view). split; first exact (view_root view).
   move=> l. change ((if is_zero (Store.acc 8856%num (lane_store view)) then owner prior
     else Some (lane_store view)) = Some origin) in Owned.
   destruct (is_zero (Store.acc 8856%num (lane_store view))) eqn:Capture.
   + rewrite (held view l Capture) (Curr origin Owned l). exact (P.fit_idempotent _ _).
   + have Same := Some_inj Owned. rewrite -Same. exact (capture_lane view l Capture).
Qed.
(* Check the actual EX source, before capture and WB routing. *)
Inductive transaction e s prev past : Prop :=
 | idle : selected e s = None -> wrote (index e) prev = false ->
   agrees_before e s prev past -> transaction e s prev past
 | retire f origin x y :
   List.In f families -> selected e s = Some (out f) -> wrote (index e) prev = true ->
   owner past = Some origin ->
   operand (left_alias f) (left f) s = x -> operand (right_alias f) (right f) s = y ->
   Store.acc 8279%num prev = from_nat 3 (code (unit_for (op f))) ->
   low 64 (Store.acc (commit_port (unit_for (op f))) origin) = low 64 (evaluate (op f) x y) ->
   transaction e s prev past.
Lemma from_transaction e s prev past :
 current prev past -> transaction e s prev past -> transfer e s prev past.
Proof.
 move=> Current T. destruct T as [No Idle Prior|f origin x y In Sel Hit Own X Y Unit Value].
 - exact (still e s prev past No Idle Prior).
 - apply (issue e s prev past f x y In Sel Hit X Y Unit).
   rewrite (Current _ Own) -!P.fit_uint_low P.fit_idempotent. by rewrite !P.fit_uint_low.
Qed.
Local Notation observation := LoFormalCircuit.LoFormalCircuit.observation_phase.
Definition transactions e choices samples result :=
 forall state stores, C.state_at [::] (C.final_state result) = Some state ->
 actual_log choices samples result stores ->
 enabled (target (path e)) choices (observation samples) state ->
 match behead stores with
 | [::] => event e (C.current_values state) [::]
 | prev::past => transaction e (C.current_values state) prev past
 end.
Theorem checked_transactions e choices samples result :
 List.In e lanes -> generated_lo_run choices samples = Some result ->
 transactions e choices samples result ->
 property (target (path e)) choices (observation samples) (C.final_state result).
Proof.
 move=> In Run Steps. apply (checked_transfer e choices samples result In Run).
 move=> st stores Root Log On. have T := Steps st stores Root Log On.
 destruct Log as [init [_ Log]]. have [Fields _] := captured_history _ _ _ _ _ Log.
 destruct stores as [|cur [|prev past]]; try exact T.
 exact (from_transaction e _ _ _ (proj1 (proj2 Fields)) T).
Qed.
End RFCommit.
Print Assumptions RFCommit.captured_history.
Print Assumptions RFCommit.checked_transactions.
