From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations LoFormalVerification LoVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics ReferenceRFStandardSourceLeaves DUTFrontendOpcodeBindings DUTFrontendOpcodeTypes DUTFrontendOpcodeWord DecoderMaskSelectedLow DecoderMaskSemantics ImmediatePayloadNodeSemantics UIntForwardingFacts LoRootInstances.
From NutProof Require DUTFrontendAssumeDisabled DUTFrontendAssumeSufficient DUTFrontendAssumeCanonicalTypes.
Module DUTFrontendAssumeSnapshot.
Local Opaque lo_module_0_stmts.
Definition accepted_word word :=
 (andB word(from_nat 32 28799)==from_nat 32 16403) ||
 ((andB word(from_nat 32 28799)==from_nat 32 20595) &&
 (extract 31 20 word \in [::from_nat 12 768;from_nat 12 772;from_nat 12 836])).
(* Program literals copied from the input archive header; this list does not assert execution or reachability. *)
Definition candidate_program_words : seq bits := [::from_Z 32(809586803%Z);from_Z 32(876695667%Z);from_Z 32(805589107%Z);from_Z 32(1065107%Z);from_Z 32(2113811%Z);from_Z 32(3162515%Z);from_Z 32(4211219%Z);from_Z 32(5259923%Z);from_Z 32(6308627%Z);from_Z 32(7357331%Z);from_Z 32(8406035%Z);from_Z 32(9454739%Z);from_Z 32(10503443%Z);from_Z 32(11552147%Z);from_Z 32(12600851%Z);from_Z 32(13649555%Z);from_Z 32(14698259%Z);from_Z 32(15746963%Z);from_Z 32(16795667%Z);from_Z 32(17844371%Z);from_Z 32(18893075%Z);from_Z 32(19941779%Z);from_Z 32(20990483%Z);from_Z 32(22039187%Z);from_Z 32(23087891%Z);from_Z 32(24136595%Z);from_Z 32(25185299%Z);from_Z 32(26234003%Z);from_Z 32(27282707%Z);from_Z 32(28331411%Z);from_Z 32(29380115%Z);from_Z 32(30428819%Z);from_Z 32(31477523%Z);from_Z 32(32526227%Z)].
Lemma candidate_program_accepted : all accepted_word candidate_program_words=true.
Proof. vm_compute. reflexivity. Qed.
Theorem original_accepted_word {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 accepted_word(low 32(Store.acc 47213%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=true -> lo_assume_frontend_assume_100 choices phase states.
Proof. unfold accepted_word. move/orP=>[Xori|/andP[CSR Address]].
 - apply(DUTFrontendAssumeSufficient.DUTFrontendAssumeSufficient.original_xori view). exact(eqP Xori).
 - apply(DUTFrontendAssumeSufficient.DUTFrontendAssumeSufficient.original_csrrwi view);first exact(eqP CSR).
   rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 31 20 32 _ (erefl true))in Address.
   exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Address).
Qed.
Theorem original_candidate_word {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 List.In(low 32(Store.acc 47213%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))candidate_program_words -> lo_assume_frontend_assume_100 choices phase states.
Proof. intro Member. apply(original_accepted_word view).
 exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ candidate_program_accepted Member).
Qed.
Theorem original_snapshot {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 (Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] \/ Store.acc 46225%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] \/ List.In(low 32(Store.acc 47213%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))candidate_program_words) -> lo_assume_frontend_assume_100 choices phase states.
Proof. intros [Valid|[Reset|Word]];[apply(DUTFrontendAssumeDisabled.DUTFrontendAssumeDisabled.original_disabled view);left;exact Valid|apply(DUTFrontendAssumeDisabled.DUTFrontendAssumeDisabled.original_disabled view);right;exact Reset|exact(original_candidate_word view Word)]. Qed.
Print Assumptions original_snapshot.
End DUTFrontendAssumeSnapshot.
