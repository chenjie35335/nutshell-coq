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
 MemoryDataAddressCapture MemoryDataHistory MemoryDataQueueDataRoute MemoryDataQueueDataFormat.
Module MemoryDataQueueDataCapture.
Import ActualFlatEdgeView ActualRegisterLane MemoryDataAddressCapture.MemoryDataAddressCapture
 MemoryDataHistory.MemoryDataHistory ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module D:=DUTMemoryStoreFormatData.
Definition source a b word s :=
 issue false s /\ Store.acc 80153%num s = zeros 3 /\ Store.acc 80468%num s = [::a;b] /\
 C.fit (Fuint 64) (Store.acc 7572%num s) = word.
Definition sent a b word := C.fit (Fuint 64) (D.format a b word).
Definition recorded a b word s := Store.acc 7%num s = sent a b word.
Lemma pending_data : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 7%num) nut_pending.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Runtime.
Context {choices phase prev input states} (v:edge_view choices phase prev input states).
Lemma save a b word : source a b word (lane_store v) ->
 recorded a b word (C.next_registers (view_state v)).
Proof.
 move=> [[Reset [_ Write]] [Idle [Size Arg]]].
 have Data:=D.idle_format_data v a b Idle Size.
 have [_ Next] := Capture.actual_payload_capture v Reset.
 unfold recorded,sent. unfold lane_store in Write,Arg,Data. by rewrite Next Write Data Arg.
Qed.
Lemma keep a b word : quiet (lane_store v) -> recorded a b word (lane_store v) ->
 recorded a b word (C.next_registers (view_state v)).
Proof.
 move=> [Reset [_ NoWrite]] H.
 have [_ Next] := Capture.actual_payload_capture v Reset.
 unfold recorded,lane_store,sent in *. by rewrite Next NoWrite H fit_idempotent.
Qed.
Lemma carry a b word old : C.state_at [::] prev = Some old ->
 recorded a b word (C.next_registers old) -> recorded a b word (lane_store v).
Proof.
 move=> Root H. unfold recorded in *.
 rewrite (lane_current_carry v 7%num 64 60%num _ _ old Root
   (Bindings.decl_split Bindings.Data) (Bindings.decl_after Bindings.Data) pending_data). exact H.
Qed.
Lemma emit a b word : recorded a b word (lane_store v) ->
 is_zero (Store.acc 1808%num (lane_store v)) = false ->
 is_zero (Store.acc 13%num (lane_store v)) = true ->
 is_zero (Store.acc 11%num (lane_store v)) = false ->
 Store.acc 9040%num (lane_store v) = sent a b word.
Proof.
 move=> Saved Response Nr Wr. unfold recorded,sent in *.
 by rewrite (MemoryDataQueueDataRoute.MemoryDataQueueDataRoute.active_report_data v Response Nr Wr) Saved fit_idempotent.
Qed.
End Runtime.
Theorem report a b word (dest:Store.t -> Prop) choices inputs result :
 generated_lo_run choices inputs = Some result ->
 trace choices inputs (source a b word) (fun s=>response false s /\ dest s) ->
 exists state, C.state_at [::] (C.final_state result) = Some state /\
   (response false (C.current_values state) /\ dest (C.current_values state)) /\
   Store.acc 9040%num (C.current_values state) = sent a b word.
Proof.
 move=> Run History.
 have [phase [prev [input [v [Saved Dst]]]]] :=
   MemoryDataHistory.MemoryDataHistory.run choices (source a b word)
   (fun s=>response false s /\ dest s) (recorded a b word)
   (fun _ _ _ _ view => save view a b word)
   (fun _ _ _ _ view => keep view a b word)
   (fun _ _ _ _ view => carry view a b word) inputs result Run History.
 exists (view_state v). split; first exact (view_root v). split; first exact Dst.
 have [[Response [[Nr Wr] _]] _] := Dst. exact (emit v a b word Saved Response Nr Wr).
Qed.
End MemoryDataQueueDataCapture.
