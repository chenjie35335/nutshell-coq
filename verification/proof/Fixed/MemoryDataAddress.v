From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 MemoryDataAddressRoute MemoryDataHistory MemoryDataAddressCapture
 MemoryDataAddressReference MemoryDataRequest MemoryDataBypass.
Module MemoryCanonicalAddress39.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
(* Address representation alone; no queue, owner, translation outcome or
   cross-processor equality appears in this predicate. *)
Definition canonical word:Prop:=size word= 64 /\
 high 25 word=(if is_zero(extract 38 38 word)then zeros 25 else ones 25).
Lemma sign_low39 word:extract 38 38(low 39 word)=extract 38 38 word.
Proof. unfold extract. by rewrite low_low. Qed.
Theorem format_roundtrip word:canonical word ->
 MemoryDataAddressRoute.MemoryDataAddressRoute.address_format(LoCircuit.LoCircuit.fit(Fuint 39)word)=word.
Proof.
 move=>[Width Upper].
 unfold MemoryDataAddressRoute.MemoryDataAddressRoute.address_format.
 rewrite !P.fit_uint_low sign_low39 -Upper.
 have Split:low 39 word++high 25 word=word by apply cat_low_high;exact(Logic.eq_sym Width).
 rewrite Split. by rewrite -Width low_size.
Qed.
Print Assumptions format_roundtrip.
End MemoryCanonicalAddress39.

Module AddressHistory.
Import ActualFlatEdgeView ActualRegisterLane MemoryDataHistory.MemoryDataHistory
 MemoryDataAddressCapture.MemoryDataAddressCapture MemoryDataAddressReference.MemoryDataAddressReference.
Definition recorded a b s := Store.acc 9%num s = C.fit (Fuint 39) (effective a b).
Definition source read a b s := issue read s /\ Store.acc 80153%num s = zeros 3 /\
 C.fit (Fuint 64) (Store.acc 7574%num s) = a /\ C.fit (Fuint 64) (Store.acc 7570%num s) = b.
Definition destination read a b s :=
 response read s /\ selected (if read then ld else st) s a b.
Definition supported read choices inputs :=
 exists a b, MemoryCanonicalAddress39.canonical (effective a b) /\
  trace choices inputs (source read a b) (destination read a b).
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids.
Section Runtime.
Context {choices phase prev input states} (v:edge_view choices phase prev input states).
Lemma save read a b : source read a b (lane_store v) ->
 recorded a b (C.next_registers (view_state v)).
Proof.
 move=> [[Reset ReqFire] [Idle [A B]]].
 have Addr := Req.idle_request_address v Idle.
 have [Next _] := Capture.actual_payload_capture v Reset.
 unfold recorded,effective. unfold lane_store in ReqFire,A,B,Addr.
 rewrite Next Req.fit39_over64. destruct read.
 - by rewrite ReqFire Addr A B ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 - have [NoRead Write] := ReqFire. by rewrite NoRead Write Addr A B ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Lemma keep a b : quiet (lane_store v) -> recorded a b (lane_store v) ->
 recorded a b (C.next_registers (view_state v)).
Proof.
 move=> [Reset [NoRead NoWrite]] H.
 have [Next _] := Capture.actual_payload_capture v Reset.
 unfold recorded,lane_store in *. by rewrite Next NoRead NoWrite H ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Lemma carry a b old : C.state_at [::] prev = Some old ->
 recorded a b (C.next_registers old) -> recorded a b (lane_store v).
Proof.
 move=> Root H. unfold recorded in *.
 rewrite (lane_current_carry v 9%num 39 60%num _ _ old Root
   (Bindings.decl_split Bindings.Address) (Bindings.decl_after Bindings.Address)
   pending_frame). exact H.
Qed.
End Runtime.
Theorem report read choices inputs result :
 generated_lo_run choices inputs = Some result -> supported read choices inputs ->
 exists a b state, C.state_at [::] (C.final_state result) = Some state /\
   destination read a b (C.current_values state) /\
   Store.acc (if read then 9052%num else 9044%num) (C.current_values state) = effective a b.
Proof.
 move=> Run [a [b [Canon History]]].
 have [phase [prev [input [v [Saved Dst]]]]] :=
   MemoryDataHistory.MemoryDataHistory.run choices (source read a b) (destination read a b) (recorded a b)
   (fun _ _ _ _ view => save view read a b)
   (fun _ _ _ _ view => keep view a b)
   (fun _ _ _ _ view => carry view a b) inputs result Run History.
 exists a,b,(view_state v). split; first exact (view_root v).
 split; first exact Dst.
 have [[Fire [Kind _]] _] := Dst.
 unfold recorded in Saved. change (Store.acc (if read then 9052%num else 9044%num) (lane_store v) = effective a b).
 destruct read.
 - rewrite (MemoryDataAddressRoute.MemoryDataAddressRoute.active_load_address v Fire Kind) Saved.
   exact (MemoryCanonicalAddress39.format_roundtrip _ Canon).
 - have [Nr Wr] := Kind.
   rewrite (MemoryDataAddressRoute.MemoryDataAddressRoute.active_store_address v Fire Nr Wr) Saved.
   exact (MemoryCanonicalAddress39.format_roundtrip _ Canon).
Qed.
End AddressHistory.

Definition store_address_bypass := AddressHistory.supported false.
Definition load_address_bypass := AddressHistory.supported true.

Section AddressChecks.
Import MemoryDataBypass.MemoryDataBypass MemoryDataAddressReference.MemoryDataAddressReference.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem store_address_at_observation choices inputs result :
 generated_lo_run choices inputs = Some result -> store_address_bypass choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_4_83 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run Scope.
 have [a [b [prior [Root [Dest Value]]]]] := AddressHistory.report false choices inputs result Run Scope.
 have [state [te Snap]] := CheckerSnapshot.CheckerSnapshot.observed choices inputs result Run.
 rewrite (CheckerSnapshot.CheckerSnapshot.root Snap) in Root. have Same := Some_inj Root. subst prior.
 have [[_ [_ [Empty Active]]] Decode] := Dest.
 apply (checked_report Snap sa ltac:(right;by left) Empty).
 change (LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 9044%num (LoCircuit.LoCircuit.current_values state)) =
   LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 13837%num (LoCircuit.LoCircuit.current_values state))).
 by rewrite Value (store Snap a b Decode Active).
Qed.
Print Assumptions store_address_at_observation.
Theorem load_address_at_observation choices inputs result :
 generated_lo_run choices inputs = Some result -> load_address_bypass choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_1_86 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run Scope.
 have [a [b [prior [Root [Dest Value]]]]] := AddressHistory.report true choices inputs result Run Scope.
 have [state [te Snap]] := CheckerSnapshot.CheckerSnapshot.observed choices inputs result Run.
 rewrite (CheckerSnapshot.CheckerSnapshot.root Snap) in Root. have Same := Some_inj Root. subst prior.
 have [[_ [_ [Empty Active]]] Decode] := Dest.
 apply (checked_report Snap la ltac:(do 3 right;by left) Empty).
 change (LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 9052%num (LoCircuit.LoCircuit.current_values state)) =
   LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 13840%num (LoCircuit.LoCircuit.current_values state))).
 by rewrite Value (load Snap a b Decode Active).
Qed.
Print Assumptions load_address_at_observation.
End AddressChecks.
