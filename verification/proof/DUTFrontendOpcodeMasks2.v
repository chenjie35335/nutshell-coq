From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import DUTFrontendOpcodeBindings DUTFrontendOpcodeTypes OpcodeWordProjection DecoderMaskMismatchProjection BooleanNodeZero ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require Import DUTFrontendOpcodeWord.
Module DUTFrontendOpcodeMasks2.




Section Actual.
Context {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Opaque LoCircuit.LoCircuit.type_env TE.vtyp.
Hypothesis Opcode : low 7(Store.acc 47213%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 7 47.
Lemma zero_46932 : Store.acc 46932%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46954%num 46932%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; true; true; true; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 361 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 173 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46930 : Store.acc 46930%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46953%num 46930%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; true; true; true; false; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 362 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 175 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46928 : Store.acc 46928%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46952%num 46928%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; true; true; true; false; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 363 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 177 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46923 : Store.acc 46923%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46925%num 46923%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 364 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 180 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46812 : Store.acc 46812%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46921%num 46812%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 365 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 183 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46810 : Store.acc 46810%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46920%num 46810%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 366 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 185 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46808 : Store.acc 46808%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46919%num 46808%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 367 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 187 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46806 : Store.acc 46806%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46918%num 46806%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 368 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 189 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46916 : Store.acc 46916%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46917%num 46916%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 14 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 369 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 191 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46913 : Store.acc 46913%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46915%num 46913%num 46815%num 32 7 16 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 370 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 194 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46909 : Store.acc 46909%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46911%num 46909%num 46815%num 32 7 16 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 371 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 198 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46798 : Store.acc 46798%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46907%num 46798%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 372 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 202 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46796 : Store.acc 46796%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46906%num 46796%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 373 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 204 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46903 : Store.acc 46903%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46905%num 46903%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 374 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 206 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46891 : Store.acc 46891%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46901%num 46891%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 375 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 210 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46882 : Store.acc 46882%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46889%num 46882%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 1 [:: true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 376 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 218 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46876 : Store.acc 46876%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46880%num 46876%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; true; true; true; true; true; false; true; true; true] 15 [:: true; false; false; false; false; false; false; false; true; false; false; false; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 377 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 224 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46872 : Store.acc 46872%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46874%num 46872%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 1 [:: false] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 378 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 228 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46862 : Store.acc 46862%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46870%num 46862%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 2 [:: false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 379 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 232 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46855 : Store.acc 46855%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46860%num 46855%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 380 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 239 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46848 : Store.acc 46848%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46853%num 46848%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; true; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 381 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 244 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46778 : Store.acc 46778%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46846%num 46778%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; false; true; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 382 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 249 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46840 : Store.acc 46840%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46845%num 46840%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 383 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 251 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46833 : Store.acc 46833%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46838%num 46833%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 384 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 257 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46772 : Store.acc 46772%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46831%num 46772%num 46815%num 32 7 16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; true; true; false; false; false; true; true; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 385 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 263 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46770 : Store.acc 46770%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46830%num 46770%num 46815%num 32 7 16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; false; true; false; false; false; true; true; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 386 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 265 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46768 : Store.acc 46768%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46829%num 46768%num 46815%num 32 7 16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; true; false; false; false; false; true; true; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 387 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 267 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46766 : Store.acc 46766%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46828%num 46766%num 46815%num 32 7 16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; true; true; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 388 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 269 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46825 : Store.acc 46825%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46827%num 46825%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 389 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 271 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46762 : Store.acc 46762%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46823%num 46762%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 390 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 275 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46760 : Store.acc 46760%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46822%num 46760%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 391 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 277 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46758 : Store.acc 46758%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46821%num 46758%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 392 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 279 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46818 : Store.acc 46818%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46820%num 46818%num 46815%num 32 7 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 14 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 393 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 281 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46754 : Store.acc 46754%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46816%num 46754%num 46815%num 32 7 16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; true; false; false; false; false; true; true; true; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 394 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 285 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46752 : Store.acc 46752%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46814%num 46752%num 46815%num 32 7 16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; true; true; true; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 395 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 287 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
End Actual.
End DUTFrontendOpcodeMasks2.
