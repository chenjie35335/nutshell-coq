From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From firrtl Require Import LoCircuit LoFormalCircuit.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import RFPortReference RFPortAssertions RFPortProduct.
Module RFIMC.
Import ReferenceLayout RFAssertions.
Local Notation phase := LoFormalCircuit.LoFormalCircuit.observation_phase.
Local Notation final := LoCircuit.LoCircuit.final_state.

(* This is a conditional result for the 21 checked ALU and multiply
   descriptors plus hold cycles. In particular, operations still requires
   guard, destination, operand and timing alignment with the actual log. *)
Definition supported choices samples result :=
 forall e, List.In e lanes -> RFProduct.operations e choices samples result.

Definition nonzero_gprs choices samples result : Prop :=
 lo_assert_backend_wbu_checker_checker_assert_42_45 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_41_46 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_40_47 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_39_48 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_38_49 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_37_50 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_36_51 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_35_52 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_34_53 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_33_54 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_32_55 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_31_56 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_30_57 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_29_58 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_28_59 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_27_60 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_26_61 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_25_62 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_24_63 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_23_64 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_22_65 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_21_66 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_20_67 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_19_68 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_18_69 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_17_70 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_16_71 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_15_72 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_14_73 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_13_74 choices (phase samples) (final result) /\
 lo_assert_backend_wbu_checker_checker_assert_12_75 choices (phase samples) (final result).

Theorem generated_nonzero_gprs choices samples result :
 generated_lo_run choices samples = Some result ->
 supported choices samples result ->
 nonzero_gprs choices samples result.
Proof.
 move=> Run Events.
 have Lane := fun e M => RFProduct.checked_operations e choices samples result M Run (Events e M).
 unfold nonzero_gprs.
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
End RFIMC.
Print Assumptions RFIMC.generated_nonzero_gprs.
