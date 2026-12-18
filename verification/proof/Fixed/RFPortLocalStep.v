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
From NutFixed Require Import RFPortArithmetic.
Module RFLocalStep.
Import RFArithmetic.
(* RFPhaseADDWritebackLocalStep and the other phase steps compare a DUT
   writeback on the previous edge with this sample's reference transition. *)
Definition selected e s : option VarOrder.T :=
 if is_zero (Store.acc 11610%num s) then None else winner (config e) s writes.
Definition wrote i prev :=
 is_zero (Store.acc 8544%num prev) && ~~is_zero (Store.acc 8429%num prev) &&
 (to_nat (Store.acc 8427%num prev) == i).
Definition prior i prev past :=
 if is_zero (Store.acc 8544%num prev) then source (latest i past) else nseq 64 false.
Lemma local_write i prev past :
 source (latest i (prev::past)) =
 if wrote i prev then low 64 (Store.acc 8425%num prev) else prior i prev past.
Proof.
 rewrite /wrote /prior. cbn [latest].
 case: (is_zero (Store.acc 8544%num prev)); last reflexivity.
 case: (is_zero (Store.acc 8429%num prev)); first reflexivity.
 case: (to_nat (Store.acc 8427%num prev) == i); last reflexivity.
 exact (P.fit_uint_low _ _).
Qed.
Definition agrees_before e s prev past :=
 low 64 (Store.acc (state_reg e) s) = prior (index e) prev past.
(* No cross-model result comparison. A write requires the real port to
   implement the selected operation on the same operands. For a hold the
   induction invariant concerns the bank before the most recent edge. *)
Inductive step e s prev past : Prop :=
 | retain : selected e s = None -> wrote (index e) prev = false ->
   agrees_before e s prev past -> step e s prev past
 | execute f x y :
   List.In f families -> selected e s = Some (out f) -> wrote (index e) prev = true ->
   operand (left_alias f) (left f) s = x -> operand (right_alias f) (right f) s = y ->
   low 64 (Store.acc 8425%num prev) = low 64 (evaluate (op f) x y) ->
   step e s prev past.
Definition event e s stores :=
 match stores with
 | prev::past => step e s prev past
 | [::] => selected e s = None /\ low 64 (Store.acc (state_reg e) s) = nseq 64 false
 end.
Lemma ref_select e s : reference_source e s =
 (if selected e s is Some id then id else state_reg e).
Proof. rewrite /reference_source /selected. by case: (is_zero _). Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp lanes dictionary writes families.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem update e stores : event e s stores ->
 low 64 (Store.acc (reference_source e s) s) = source (latest (index e) stores).
Proof.
 rewrite ref_select. destruct stores as [|prev past].
 - move=> [No Data]. rewrite No. exact Data.
 - move=> Step. rewrite local_write.
   destruct Step as [No Idle IH|f x y In Sel Hit Left Right Data].
   + rewrite No Idle. exact IH.
   + rewrite Sel Hit (actual_data snap f In) /expression Left Right. exact (esym Data).
Qed.
End Runtime.
Local Notation observation := LoFormalCircuit.LoFormalCircuit.observation_phase.
Definition events e choices inputs result :=
 forall state stores, C.state_at [::] (C.final_state result) = Some state ->
 actual_log choices inputs result stores ->
 enabled (target (path e)) choices (observation inputs) state ->
 event e (C.current_values state) (behead stores).
Lemma from_events e choices inputs result :
 generated_lo_run choices inputs = Some result ->
 events e choices inputs result -> aligned e choices inputs result.
Proof.
 move=> Run Events state stores Root Log On.
 have [st [te Snap]] := S.observed choices inputs result Run.
 rewrite (S.root Snap) in Root. have Eq := Some_inj Root. subst state.
 have U := update Snap e (behead stores) (Events st stores (S.root Snap) Log On).
 cbv zeta. rewrite U. destruct (latest (index e) (behead stores)); last reflexivity.
 exact (P.fit_uint_low _ _).
Qed.
Theorem generated_event e choices inputs result :
 List.In e lanes -> generated_lo_run choices inputs = Some result ->
 events e choices inputs result ->
 property (target (path e)) choices (observation inputs) (C.final_state result).
Proof.
 move=> In Run Ev.
 exact (generated e choices inputs result In Run (from_events e choices inputs result Run Ev)).
Qed.
End RFLocalStep.
Print Assumptions RFLocalStep.generated_event.
