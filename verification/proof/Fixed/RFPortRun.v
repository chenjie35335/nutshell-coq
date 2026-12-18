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
Module RFTrace.
Import ActualFlatEdgeView ActualRegisterLane DUTRFSharedMetadata DUTRFSharedRegisterView
 DUTRFSharedInitialization DUTRFSharedTransitionView ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import LoRunPrefixSamples.LoRunPrefixSamples.
Strategy -100 [nut_pending nut_initial_known].

(* The RF writeback port drives all nonzero lanes on a single edge. *)
Definition writeback (s:Store.t) i old :=
 if is_zero (Store.acc 8544%num s) then
   if is_zero (Store.acc 8429%num s) then old
   else if to_nat (Store.acc 8427%num s) == i
        then C.fit (Fuint 64) (Store.acc 8425%num s) else old
 else from_nat 64 0.
Definition bank i := N.of_nat (81181 - 3*i).
Lemma lane_index p : List.In p lanes -> rf_index p < 32.
Proof.
 move=> In. have M : List.In (rf_index p) (map rf_index lanes) := List.in_map rf_index lanes p In.
 rewrite lanes_cover_nonzero_registers in M.
 have H : all (fun i => i < 32) (iota 1 31) by vm_compute; reflexivity.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ H M).
Qed.
Lemma bank_id p : List.In p lanes -> rf_register p = bank (rf_index p).
Proof.
 move=> In. unfold lanes in In. apply List.in_map_iff in In as [x [<- _]]. reflexivity.
Qed.
Lemma decode p s : List.In p lanes -> size (Store.acc 8427%num s) = 5 ->
 transition_value p s = writeback s (rf_index p) (Store.acc (rf_register p) s).
Proof.
 move=> In Width. have Bound := lane_index p In.
 have Dest := to_nat_bounded (Store.acc 8427%num s). rewrite Width in Dest.
 have Enc := from_nat_to_nat (Store.acc 8427%num s). rewrite Width in Enc.
 have Same := RFReadComparison.RFReadComparison.encoded_five_equal _ _ Dest Bound.
 rewrite Enc in Same.
 unfold lanes in In. apply List.in_map_iff in In as [[i w] [<- _]].
 change ((Store.acc 8427%num s == from_nat 5 i) = (to_nat (Store.acc 8427%num s) == i)) in Same.
 unfold transition_value,writeback.
 cbn [lane rf_reset rf_write_enable rf_write_data rf_destination rf_index].
 by rewrite Same.
Qed.

(* Track the same module state at each prefix. Initial has no write event.
   Every following edge consumes exactly the preceding next-register bank. *)
Definition wide (st:C.module_state) :=
 forall p, List.In p lanes -> size (Store.acc (rf_register p) (C.next_registers st)) = 64.
Definition update (old st:C.module_state) :=
 forall p, List.In p lanes ->
 let id := rf_register p in
 let first := Store.acc id (C.next_registers old) in
 Store.acc id (C.current_values st) = first /\
 Store.acc id (C.next_registers st) = writeback (C.current_values st) (rf_index p) first.

Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module lanes.
Inductive history choices (initial:C.circuit_state) : seq C.sample -> C.circuit_state -> C.module_state -> Prop :=
| start st : C.state_at [::] initial = Some st ->
 (forall p, List.In p lanes ->
  Store.acc (rf_register p) (C.current_values st) = nseq 64 false /\
  Store.acc (rf_register p) (C.next_registers st) = nseq 64 false) ->
 history choices initial [::] initial st
| cycle prefix previous old sample states st :
 history choices initial prefix previous old ->
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] previous sample false = Some states ->
 C.state_at [::] states = Some st -> update old st ->
 history choices initial (rcons prefix sample) states st.

Lemma replay choices initial xs states initial_sample :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] initial_sample true = Some initial ->
 ProtocolRun.execute choices initial xs states ->
 exists st, C.state_at [::] states = Some st /\ wide st /\ history choices initial xs states st.
Proof.
 move=> Init. revert states. induction xs as [|sample prefix IH] using List.rev_ind; intros states Exec.
 - change (Some initial = Some states) in Exec. rewrite <- (Some_inj Exec).
   have [st [Root All]] := initial_all_nonzero_rf_zero choices initial_sample initial Init.
   exists st. split; first exact Root.
   have Zero := proj1 (List.Forall_forall _ _) All.
   split.
   + move=> p In. by rewrite (proj2 (Zero p In)) size_nseq.
   + exact (start choices initial st Root Zero).
 - change (ProtocolRun.execute choices initial (prefix ++ [::sample]) states) in Exec. rewrite cats1 in Exec.
   change (exists st, C.state_at [::] states = Some st /\ wide st /\ history choices initial (prefix ++ [::sample]) states st). rewrite cats1.
   have [prev [Before Eval]] := ProtocolRun.split_last choices initial prefix sample states Exec.
   have [old [Root [Width Trace]]] := IH prev Before.
   have [view _] := successful_edge_view choices (F.Cycle (size prefix)) prev sample states Eval.
   exists (view_state view). split; first exact (view_root view). split.
   + move=> p In. exact (lane_next_width p choices _ prev sample states view In).
   + apply (cycle choices initial prefix prev old sample states (view_state view) Trace Eval (view_root view)).
     move=> p In. cbn zeta.
     have [_ After] := DUTRFSharedFrameCertificates.lane_declaration_frames p In.
     have Carry := lane_current_carry view (rf_register p) 64 8545%num
       (take (DUTRFSharedFrameCertificates.declaration_position p) lo_module_0_stmts)
       (drop (DUTRFSharedFrameCertificates.declaration_position p).+1 lo_module_0_stmts) old Root
       (lane_declaration_split p In) After (DUTRFSharedFrameCertificates.lane_pending_frame p In).
     split; first exact Carry.
     have Current : size (Store.acc (rf_register p) (lane_store view)) = 64 by rewrite Carry (Width p In).
     have [_ Dest] := lane_destination_type_width p choices _ prev sample states view In.
     rewrite (lane_destination_id p In) in Dest.
     rewrite (lane_next_transition p choices _ prev sample states view In Current)
       (decode p (lane_store view) In Dest) Carry. reflexivity.
Qed.

Theorem generated_bank_history choices inputs result :
 generated_lo_run choices inputs = Some result ->
 exists initial st,
 ProtocolRun.initial_run choices inputs initial /\
 C.state_at [::] (C.final_state result) = Some st /\
 wide st /\ history choices initial (samples inputs) (C.final_state result) st.
Proof.
 move=> Run. have [initial [Init Exec]] := successful_run_exact_samples choices 0%num
   [::lo_module_0] lo_module_0_ports lo_module_0_stmts inputs result nutcore_top_lookup
   (ResetExecution.generated_run_original choices inputs result Run).
 have [st Facts] := replay choices initial (samples inputs) (C.final_state result) _ Init Exec.
 exists initial,st. exact (conj Init Facts).
Qed.
Print Assumptions generated_bank_history.
End RFTrace.
