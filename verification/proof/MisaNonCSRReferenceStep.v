From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaReferenceActualChoice MisaReferenceClockEffects MisaReferenceInitialValue ReferenceRFStandardSourceLeaves ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module MisaNonCSRReferenceStep.
Module S:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition no_csr_instruction(store:Store.t):Prop:=
 is_zero(Store.acc 19917%num store)=true /\
 is_zero(Store.acc 18992%num store)=true /\
 is_zero(Store.acc 18066%num store)=true /\
 is_zero(Store.acc 17133%num store)=true /\
 is_zero(Store.acc 16207%num store)=true /\
 is_zero(Store.acc 15276%num store)=true.
Lemma no_choice(store:Store.t):no_csr_instruction store ->S.choice_10205 store=None.
Proof.
 move=>[C0[C1[C2[C3[C4 C5]]]]].
 rewrite /S.choice_10205 /S.choice_14580 /S.choice_14663 /S.choice_15324 /S.choice_15419 /S.choice_15477 /S.choice_15503 /S.choice_15323 /S.choice_16255 /S.choice_16349 /S.choice_16407 /S.choice_16433 /S.choice_16254 /S.choice_17181 /S.choice_17275 /S.choice_17333 /S.choice_17180 /S.choice_18114 /S.choice_18208 /S.choice_18266 /S.choice_18292 /S.choice_18113 /S.choice_19040 /S.choice_19134 /S.choice_19192 /S.choice_19218 /S.choice_19039 /S.choice_19943 /S.choice_20037 /S.choice_20095 /S.choice_15927 /S.choice_16856 /S.choice_17756 /S.choice_18715 /S.choice_19641 /S.choice_20545 /S.choice_14662.
 case:(is_zero(Store.acc 9772%num store));first reflexivity.
 by rewrite C5 C4 C3 C2 C1 C0.
Qed.
Theorem actual_c_preserved {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states):
 no_csr_instruction(A.lane_store view) ->
 extract 2 2(Store.acc 9697%num(A.lane_store view))=[::true] ->
 extract 2 2(Store.acc 9697%num(C.next_registers(V.view_state view)))=[::true].
Proof.
 move=>NoCSR CBit.
 rewrite(MisaReferenceClockEffects.MisaReferenceClockEffects.actual_next view)(no_choice _ NoCSR).
 case:(is_zero(Store.acc 8902%num(A.lane_store view))).
 - rewrite P.fit_uint_low(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 2 2 64 _ Logic.eq_refl). exact CBit.
 - reflexivity.
Qed.
Print Assumptions actual_c_preserved.
End MisaNonCSRReferenceStep.
