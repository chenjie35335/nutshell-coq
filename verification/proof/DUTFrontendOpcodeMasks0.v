From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import DUTFrontendOpcodeBindings DUTFrontendOpcodeTypes OpcodeWordProjection DecoderMaskMismatchProjection BooleanNodeZero ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require Import DUTFrontendOpcodeWord.
Module DUTFrontendOpcodeMasks0.




Section Actual.
Context {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Opaque LoCircuit.LoCircuit.type_env TE.vtyp.
Hypothesis Opcode : low 7(Store.acc 47213%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 7 47.
Lemma zero_47141 : Store.acc 47141%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47144%num 47141%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 13 [:: true; true; false; false; true; true; true; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 291 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 34 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47140 : Store.acc 47140%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47143%num 47140%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; true; true; true; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 292 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 35 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47138 : Store.acc 47138%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47142%num 47138%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; true; true; true; false; false; false; false; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 293 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 37 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47134 : Store.acc 47134%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47137%num 47134%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; true; true; false; false; false; false; false; true; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 294 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 39 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47133 : Store.acc 47133%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47136%num 47133%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; true; true; false; false; false; false; false; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 295 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 40 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47131 : Store.acc 47131%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47135%num 47131%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; true; true; false; false; false; false; false; true; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 296 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 42 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47074 : Store.acc 47074%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47126%num 47074%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 5 [:: true; true; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 297 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 46 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47073 : Store.acc 47073%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47125%num 47073%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; true; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 298 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 47 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47071 : Store.acc 47071%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47124%num 47071%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; true; false; false; false; false; false; false; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 299 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 49 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47069 : Store.acc 47069%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47123%num 47069%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; false; false; false; false; false; false; false; true; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 300 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 51 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47067 : Store.acc 47067%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47122%num 47067%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; false; false; false; false; false; false; false; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 301 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 53 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47065 : Store.acc 47065%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47121%num 47065%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 302 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 55 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47063 : Store.acc 47063%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47120%num 47063%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true] 13 [:: true; true; false; false; true; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 303 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 57 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47061 : Store.acc 47061%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47119%num 47061%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true] 15 [:: true; true; false; false; true; false; false; false; false; false; false; false; true; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 304 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 59 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47059 : Store.acc 47059%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47118%num 47059%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true] 31 [:: true; true; false; false; true; false; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 305 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 61 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47057 : Store.acc 47057%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47117%num 47057%num 46815%num 32 7 7 [:: true; true; true; true; true; true; true] 6 [:: true; true; true; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 306 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 63 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47055 : Store.acc 47055%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47116%num 47055%num 46815%num 32 7 7 [:: true; true; true; true; true; true; true] 5 [:: true; true; true; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 307 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 65 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47053 : Store.acc 47053%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47115%num 47053%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 6 [:: true; true; false; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 308 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 67 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47051 : Store.acc 47051%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47114%num 47051%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 14 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 309 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 69 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47049 : Store.acc 47049%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47113%num 47049%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 14 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 310 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 71 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47047 : Store.acc 47047%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47112%num 47047%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 311 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 73 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47045 : Store.acc 47045%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47111%num 47045%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 312 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 75 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47043 : Store.acc 47043%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47110%num 47043%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 313 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 77 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47041 : Store.acc 47041%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47109%num 47041%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 13 [:: true; true; false; false; true; true; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 314 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 79 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47039 : Store.acc 47039%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47108%num 47039%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 315 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 81 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47037 : Store.acc 47037%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47107%num 47037%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 31 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 316 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 83 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47035 : Store.acc 47035%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47106%num 47035%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 31 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 317 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 85 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47033 : Store.acc 47033%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47105%num 47033%num 46815%num 32 7 7 [:: true; true; true; true; true; true; true] 7 [:: true; true; true; true; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 318 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 87 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47031 : Store.acc 47031%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47104%num 47031%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 7 [:: true; true; true; false; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 319 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 89 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47029 : Store.acc 47029%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47103%num 47029%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 7 [:: true; true; false; false; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 320 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 91 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47027 : Store.acc 47027%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47102%num 47027%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 13 [:: true; true; false; false; false; true; true; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 321 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 93 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47025 : Store.acc 47025%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47101%num 47025%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; true; true; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 322 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 95 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47023 : Store.acc 47023%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47100%num 47023%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; true; true; false; false; false; false; false; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 323 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 97 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47021 : Store.acc 47021%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47099%num 47021%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; true; true; false; false; false; false; false; true; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 324 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 99 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47019 : Store.acc 47019%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47098%num 47019%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; true; true; false; false; false; false; false; true; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 325 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 101 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
End Actual.
End DUTFrontendOpcodeMasks0.
