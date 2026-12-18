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
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation.
Import RFEffect RFObservation.
Module RFAssertions.
Lemma route_split : routes = take 39 routes ++ rev (map path lanes) ++ drop 70 routes.
Proof. reflexivity. Qed.
Lemma reversed {A:Type} (x:A) xs : List.In x xs -> List.In x (rev xs).
Proof.
 induction xs as [|y ys IH]; first exact (fun h=>h).
 rewrite rev_cons -cats1. move=> [Eq|M]; apply List.in_or_app.
 - right. left. exact Eq.
 - left. exact (IH M).
Qed.
Lemma routed e : List.In e lanes -> List.In (path e) routes.
Proof.
 move=> In. rewrite {1}route_split. apply List.in_or_app. right.
 apply List.in_or_app. left. apply reversed. exact (List.in_map path lanes e In).
Qed.

Local Notation observation := LoFormalCircuit.LoFormalCircuit.observation_phase.
(* This remaining obligation concerns raw write data and retained reference
   state only. The DUT owner is the last preceding nonzero write after reset.
   The reference source is selected directly by the instruction-row guards. *)
Definition aligned e choices inputs result :=
 forall state stores, C.state_at [::] (C.final_state result) = Some state ->
 actual_log choices inputs result stores ->
 enabled (target (path e)) choices (observation inputs) state ->
 let s := C.current_values state in
 low 64 (Store.acc (reference_source e s) s) =
 match latest (index e) (behead stores) with
 | Some owner => low 64 (Store.acc 8425%num owner)
 | None => nseq 64 false
 end.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env S.table S.base TE.vtyp.
Theorem generated e choices inputs result :
 List.In e lanes ->
 generated_lo_run choices inputs = Some result ->
 aligned e choices inputs result ->
 property (target (path e)) choices (observation inputs) (C.final_state result).
Proof.
 move=> In Run Agree. have [state [te Snap]] := S.observed choices inputs result Run.
 have [st [stores [Root [Log Values]]]] := generated_observation choices inputs result Run.
 rewrite (S.root Snap) in Root. have Eq := Some_inj Root. subst st.
 have [_ [_ [DUT Size]]] := facts e In.
 have Member : List.In (index e) (iota 1 31).
 { rewrite -indices. exact (List.in_map index lanes e In). }
 apply (from_sources Snap (path e) (routed e In)).
 move=> On. have Match := Agree state stores (S.root Snap) Log On.
 rewrite DUT Size (Values _ Member) (P.fit_at_width _ _ (source_width _)) (effect Snap e In).
 symmetry. destruct (latest (index e) (behead stores)); last exact Match.
 rewrite /source P.fit_uint_low. exact Match.
Qed.
Print Assumptions generated.
Definition lane_1 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 0.
Lemma member_1 : List.In lane_1 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert75 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_1 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_12_75 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_1 choices inputs result member_1). Qed.

Definition lane_2 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 1.
Lemma member_2 : List.In lane_2 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert74 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_2 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_13_74 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_2 choices inputs result member_2). Qed.

Definition lane_3 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 2.
Lemma member_3 : List.In lane_3 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert73 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_3 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_14_73 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_3 choices inputs result member_3). Qed.

Definition lane_4 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 3.
Lemma member_4 : List.In lane_4 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert72 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_4 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_15_72 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_4 choices inputs result member_4). Qed.

Definition lane_5 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 4.
Lemma member_5 : List.In lane_5 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert71 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_5 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_16_71 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_5 choices inputs result member_5). Qed.

Definition lane_6 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 5.
Lemma member_6 : List.In lane_6 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert70 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_6 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_17_70 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_6 choices inputs result member_6). Qed.

Definition lane_7 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 6.
Lemma member_7 : List.In lane_7 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert69 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_7 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_18_69 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_7 choices inputs result member_7). Qed.

Definition lane_8 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 7.
Lemma member_8 : List.In lane_8 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert68 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_8 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_19_68 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_8 choices inputs result member_8). Qed.

Definition lane_9 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 8.
Lemma member_9 : List.In lane_9 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert67 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_9 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_20_67 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_9 choices inputs result member_9). Qed.

Definition lane_10 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 9.
Lemma member_10 : List.In lane_10 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert66 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_10 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_21_66 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_10 choices inputs result member_10). Qed.

Definition lane_11 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 10.
Lemma member_11 : List.In lane_11 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert65 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_11 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_22_65 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_11 choices inputs result member_11). Qed.

Definition lane_12 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 11.
Lemma member_12 : List.In lane_12 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert64 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_12 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_23_64 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_12 choices inputs result member_12). Qed.

Definition lane_13 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 12.
Lemma member_13 : List.In lane_13 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert63 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_13 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_24_63 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_13 choices inputs result member_13). Qed.

Definition lane_14 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 13.
Lemma member_14 : List.In lane_14 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert62 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_14 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_25_62 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_14 choices inputs result member_14). Qed.

Definition lane_15 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 14.
Lemma member_15 : List.In lane_15 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert61 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_15 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_26_61 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_15 choices inputs result member_15). Qed.

Definition lane_16 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 15.
Lemma member_16 : List.In lane_16 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert60 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_16 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_27_60 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_16 choices inputs result member_16). Qed.

Definition lane_17 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 16.
Lemma member_17 : List.In lane_17 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert59 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_17 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_28_59 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_17 choices inputs result member_17). Qed.

Definition lane_18 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 17.
Lemma member_18 : List.In lane_18 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert58 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_18 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_29_58 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_18 choices inputs result member_18). Qed.

Definition lane_19 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 18.
Lemma member_19 : List.In lane_19 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert57 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_19 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_30_57 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_19 choices inputs result member_19). Qed.

Definition lane_20 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 19.
Lemma member_20 : List.In lane_20 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert56 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_20 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_31_56 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_20 choices inputs result member_20). Qed.

Definition lane_21 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 20.
Lemma member_21 : List.In lane_21 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert55 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_21 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_32_55 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_21 choices inputs result member_21). Qed.

Definition lane_22 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 21.
Lemma member_22 : List.In lane_22 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert54 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_22 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_33_54 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_22 choices inputs result member_22). Qed.

Definition lane_23 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 22.
Lemma member_23 : List.In lane_23 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert53 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_23 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_34_53 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_23 choices inputs result member_23). Qed.

Definition lane_24 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 23.
Lemma member_24 : List.In lane_24 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert52 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_24 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_35_52 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_24 choices inputs result member_24). Qed.

Definition lane_25 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 24.
Lemma member_25 : List.In lane_25 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert51 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_25 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_36_51 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_25 choices inputs result member_25). Qed.

Definition lane_26 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 25.
Lemma member_26 : List.In lane_26 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert50 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_26 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_37_50 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_26 choices inputs result member_26). Qed.

Definition lane_27 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 26.
Lemma member_27 : List.In lane_27 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert49 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_27 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_38_49 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_27 choices inputs result member_27). Qed.

Definition lane_28 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 27.
Lemma member_28 : List.In lane_28 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert48 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_28 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_39_48 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_28 choices inputs result member_28). Qed.

Definition lane_29 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 28.
Lemma member_29 : List.In lane_29 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert47 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_29 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_40_47 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_29 choices inputs result member_29). Qed.

Definition lane_30 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 29.
Lemma member_30 : List.In lane_30 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert46 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_30 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_41_46 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_30 choices inputs result member_30). Qed.

Definition lane_31 := nth (Entry 0 0 route_RF_next_1 [::]) lanes 30.
Lemma member_31 : List.In lane_31 lanes.
Proof. apply nth_list_member. reflexivity. Qed.
Theorem generated_assert45 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 aligned lane_31 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_42_45 choices
   (observation inputs) (C.final_state result).
Proof. exact (generated lane_31 choices inputs result member_31). Qed.

Print Assumptions generated_assert45.
Print Assumptions generated_assert75.
End RFAssertions.
