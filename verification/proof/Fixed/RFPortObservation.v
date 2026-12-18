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
From NutFixed Require Import RFPortRun CheckerRows CheckerRoutes CheckerWiring.
Module RFObservation.
Import ActualFlatEdgeView DUTRFSharedMetadata ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import LoRunPrefixSamples.LoRunPrefixSamples RFTrace.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env R.eval_module lanes.

(* Most recent cycle first. A read of the register bank precedes the current
   cycle's write, so the checker sees the winner in the tail of this log. *)
Inductive logged choices initial : seq C.sample -> C.circuit_state -> seq Store.t -> Prop :=
| empty : logged choices initial [::] initial [::]
| append prefix previous prior sample states st :
 logged choices initial prefix previous prior ->
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] previous sample false = Some states ->
 C.state_at [::] states = Some st ->
 logged choices initial (rcons prefix sample) states (C.current_values st :: prior).

Fixpoint latest (i:nat) (stores:seq Store.t) : option Store.t :=
 match stores with
 | [::] => None
 | s::rest =>
   if is_zero (Store.acc 8544%num s) then
     if is_zero (Store.acc 8429%num s) then latest i rest
     else if to_nat (Store.acc 8427%num s) == i then Some s else latest i rest
   else None
 end.
Definition source (owner:option Store.t) :=
 if owner is Some s then C.fit (Fuint 64) (Store.acc 8425%num s) else nseq 64 false.
Lemma latest_step s rest i :
 writeback s i (source (latest i rest)) = source (latest i (s::rest)).
Proof.
 rewrite /writeback /=.
 case: (is_zero (Store.acc 8544%num s)); last reflexivity.
 case: (is_zero (Store.acc 8429%num s)); first reflexivity.
 by case: (to_nat (Store.acc 8427%num s) == i).
Qed.
Lemma source_width owner : size (source owner) = 64.
Proof. destruct owner; unfold source; [by rewrite fit_uint_low size_low|reflexivity]. Qed.
Lemma from_history choices initial xs states st :
 history choices initial xs states st ->
 exists stores, logged choices initial xs states stores /\
 forall p, List.In p lanes ->
 Store.acc (rf_register p) (C.current_values st) = source (latest (rf_index p) (behead stores)) /\
 Store.acc (rf_register p) (C.next_registers st) = source (latest (rf_index p) stores).
Proof.
 move=> Trace. induction Trace as [st Root Zero|prefix previous old sample states st Trace IH Eval Root Update].
 - exists [::]. split; first constructor. exact Zero.
 - destruct IH as [prior [Log Values]]. exists (C.current_values st :: prior). split.
   + exact (append choices initial prefix previous prior sample states st Log Eval Root).
   + move=> p Member. have [Carry Next] := Update p Member.
     have [_ Old] := Values p Member. split.
     * exact (eq_trans Carry Old).
     * by rewrite Next Old latest_step.
Qed.

Definition actual_log choices inputs result stores :=
 exists initial, ProtocolRun.initial_run choices inputs initial /\
 logged choices initial (samples inputs) (C.final_state result) stores.
Theorem generated_observation choices inputs result :
 generated_lo_run choices inputs = Some result ->
 exists st stores, C.state_at [::] (C.final_state result) = Some st /\
 actual_log choices inputs result stores /\
 forall i, List.In i (iota 1 31) ->
 Store.acc (bank i) (C.current_values st) = source (latest i (behead stores)).
Proof.
 move=> Run. have [initial [st [Init [Root [_ Trace]]]]] := generated_bank_history choices inputs result Run.
 have [stores [Log Values]] := from_history _ _ _ _ _ Trace.
 exists st,stores. split; first exact Root. split; first (exists initial; exact (conj Init Log)).
 move=> i In. rewrite <- lanes_cover_nonzero_registers in In.
 apply List.in_map_iff in In as [p [<- Member]].
 rewrite -(bank_id p Member). exact (proj1 (Values p Member)).
Qed.
End RFObservation.
Print Assumptions RFObservation.generated_observation.
