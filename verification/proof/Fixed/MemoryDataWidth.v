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
 MemoryDataWidthRoute MemoryDataHistory MemoryDataCapture MemoryDataSizes MemoryDataBypass.
Module WidthHistory.
Import ActualFlatEdgeView ActualRegisterLane MemoryDataHistory.MemoryDataHistory
 MemoryDataCapture.MemoryDataCapture MemoryDataSizes.MemoryDataSizes.
Definition recorded a b s := Store.acc 5%num s = encoded a b.
Definition source read a b s := issue read s /\ Store.acc 101%num s = [::a;b;false].
Definition destination read a b s :=
 response read s /\ selected (if read then ld else st) s = Some (tag a b).
Definition supported read choices inputs :=
 exists a b, trace choices inputs (source read a b) (destination read a b).
Lemma fit a b : C.fit (Fuint 7) (encoded a b) = encoded a b.
Proof. by destruct a,b. Qed.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids.
Section Runtime.
Context {choices phase prev input states} (v:edge_view choices phase prev input states).
Lemma save read a b : source read a b (lane_store v) ->
 recorded a b (C.next_registers (view_state v)).
Proof.
 move=> [[Reset Req] Size].
 have [W R] := Map.actual_width_maps v a b Size.
 have Next := Capture.actual_width_capture v Reset.
 unfold recorded. rewrite Next W R. unfold lane_store in Req.
 destruct read.
 - rewrite Req. exact (fit a b).
 - have [NoRead Write] := Req. rewrite NoRead Write. exact (fit a b).
Qed.
Lemma keep a b : quiet (lane_store v) -> recorded a b (lane_store v) ->
 recorded a b (C.next_registers (view_state v)).
Proof.
 move=> [Reset [NoRead NoWrite]] H. unfold recorded,lane_store in *.
 rewrite (Capture.actual_width_capture v Reset) NoRead NoWrite H. exact (fit a b).
Qed.
Lemma carry a b old : C.state_at [::] prev = Some old ->
 recorded a b (C.next_registers old) -> recorded a b (lane_store v).
Proof.
 move=> Root H. unfold recorded in *.
 rewrite (lane_current_carry v 5%num 7 60%num _ _ old Root
   (Bindings.decl_split Bindings.Width) (Bindings.decl_after Bindings.Width)
   (Edge.pending_frame Bindings.Width)). exact H.
Qed.
End Runtime.
Theorem report read choices inputs result :
 generated_lo_run choices inputs = Some result -> supported read choices inputs ->
 exists a b state, C.state_at [::] (C.final_state result) = Some state /\
   destination read a b (C.current_values state) /\
   Store.acc (if read then 9050%num else 9042%num) (C.current_values state) = encoded a b.
Proof.
 move=> Run [a [b History]].
 have [phase [prev [input [v [Saved Dst]]]]] :=
   MemoryDataHistory.MemoryDataHistory.run choices (source read a b) (destination read a b) (recorded a b)
   (fun _ _ _ _ view => save view read a b)
   (fun _ _ _ _ view => keep view a b)
   (fun _ _ _ _ view => carry view a b) inputs result Run History.
 exists a,b,(view_state v). split; first exact (view_root v).
 split; first exact Dst.
 have [[Fire [Kind _]] _] := Dst.
 have [Load Store] := MemoryDataWidthRoute.MemoryDataWidthRoute.active_report_widths v Fire.
 unfold recorded in Saved. change (Store.acc (if read then 9050%num else 9042%num) (lane_store v) = encoded a b).
 destruct read.
 - rewrite (Load Kind) Saved. exact (fit a b).
 - have [Nr Wr] := Kind. rewrite (Store Nr Wr) Saved. exact (fit a b).
Qed.
End WidthHistory.

Definition store_width_bypass := WidthHistory.supported false.
Definition load_width_bypass := WidthHistory.supported true.

Section WidthChecks.
Import MemoryDataBypass.MemoryDataBypass MemoryDataSizes.MemoryDataSizes.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem store_width_at_observation choices inputs result :
 generated_lo_run choices inputs = Some result -> store_width_bypass choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_5_82 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run Scope.
 have [a [b [prior [Root [Dest Value]]]]] := WidthHistory.report false choices inputs result Run Scope.
 have [state [te Snap]] := CheckerSnapshot.CheckerSnapshot.observed choices inputs result Run.
 rewrite (CheckerSnapshot.CheckerSnapshot.root Snap) in Root. have Same := Some_inj Root. subst prior.
 have [[_ [_ [Empty Active]]] Decode] := Dest.
 apply (checked_report Snap sw ltac:(by left) Empty).
 change (LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc 9042%num (LoCircuit.LoCircuit.current_values state)) =
   LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc 13836%num (LoCircuit.LoCircuit.current_values state))).
 by rewrite Value (store Snap a b Decode Active).
Qed.
Print Assumptions store_width_at_observation.
Theorem load_width_at_observation choices inputs result :
 generated_lo_run choices inputs = Some result -> load_width_bypass choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_2_85 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run Scope.
 have [a [b [prior [Root [Dest Value]]]]] := WidthHistory.report true choices inputs result Run Scope.
 have [state [te Snap]] := CheckerSnapshot.CheckerSnapshot.observed choices inputs result Run.
 rewrite (CheckerSnapshot.CheckerSnapshot.root Snap) in Root. have Same := Some_inj Root. subst prior.
 have [[_ [_ [Empty Active]]] Decode] := Dest.
 apply (checked_report Snap lw ltac:(do 2 right;by left) Empty).
 change (LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc 9050%num (LoCircuit.LoCircuit.current_values state)) =
   LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc 13839%num (LoCircuit.LoCircuit.current_values state))).
 by rewrite Value (load Snap a b Decode Active).
Qed.
Print Assumptions load_width_at_observation.
End WidthChecks.
