From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaReferenceActualChoice MisaReferenceClockEffects MisaReferenceInitialValue ReferenceRFStandardSourceLeaves ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module MisaNonCSRReferenceStep.





Definition no_csr_instruction(store:Store.t):Prop:=
 is_zero(Store.acc 19917%num store)=true /\
 is_zero(Store.acc 18992%num store)=true /\
 is_zero(Store.acc 18066%num store)=true /\
 is_zero(Store.acc 17133%num store)=true /\
 is_zero(Store.acc 16207%num store)=true /\
 is_zero(Store.acc 15276%num store)=true.
Lemma no_choice(store:Store.t):no_csr_instruction store ->NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_10205 store=None.
Proof.
 move=>[C0[C1[C2[C3[C4 C5]]]]].
 rewrite /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_10205 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_14580 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_14663 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_15324 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_15419 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_15477 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_15503 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_15323 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_16255 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_16349 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_16407 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_16433 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_16254 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_17181 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_17275 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_17333 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_17180 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_18114 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_18208 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_18266 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_18292 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_18113 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_19040 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_19134 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_19192 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_19218 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_19039 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_19943 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_20037 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_20095 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_15927 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_16856 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_17756 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_18715 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_19641 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_20545 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_14662.
 case:(is_zero(Store.acc 9772%num store));first reflexivity.
 by rewrite C5 C4 C3 C2 C1 C0.
Qed.
Theorem actual_c_preserved {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 no_csr_instruction(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 extract 2 2(Store.acc 9697%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true] ->
 extract 2 2(Store.acc 9697%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=[::true].
Proof.
 move=>NoCSR CBit.
 rewrite(MisaReferenceClockEffects.MisaReferenceClockEffects.actual_next view)(no_choice _ NoCSR).
 case:(is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 2 2 64 _ Logic.eq_refl). exact CBit.
 - reflexivity.
Qed.
Print Assumptions actual_c_preserved.
End MisaNonCSRReferenceStep.
