From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import DUTFrontendOpcodeBindings DUTFrontendOpcodeTypes OpcodeWordProjection DecoderMaskMismatchProjection BooleanNodeZero ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require Import DUTFrontendOpcodeWord.
Module DUTFrontendOpcodeMasks1.




Section Actual.
Context {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Opaque LoCircuit.LoCircuit.type_env TE.vtyp.
Hypothesis Opcode : low 7(Store.acc 47213%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 7 47.
Lemma zero_47017 : Store.acc 47017%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47097%num 47017%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 2 [:: true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 326 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 103 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47015 : Store.acc 47015%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47096%num 47015%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 13 [:: true; true; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 327 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 105 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47013 : Store.acc 47013%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47095%num 47013%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 328 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 107 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47011 : Store.acc 47011%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47094%num 47011%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 329 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 109 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47009 : Store.acc 47009%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47093%num 47009%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; false; false; false; false; false; false; false; true; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 330 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 111 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47007 : Store.acc 47007%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47092%num 47007%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 6 [:: true; true; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 331 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 113 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47005 : Store.acc 47005%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47091%num 47005%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 13 [:: true; true; false; false; false; true; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 332 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 115 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47003 : Store.acc 47003%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47090%num 47003%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; false; true; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 333 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 117 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_47001 : Store.acc 47001%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47089%num 47001%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 4 [:: true; true; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 334 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 119 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46999 : Store.acc 46999%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47088%num 46999%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] 7 [:: true; true; false; false; true; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 335 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 121 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46997 : Store.acc 46997%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47087%num 46997%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] 21 [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 336 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 123 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46995 : Store.acc 46995%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47086%num 46995%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 5 [:: true; true; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 337 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 125 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46993 : Store.acc 46993%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47085%num 46993%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 13 [:: true; true; false; true; true; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 338 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 127 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46991 : Store.acc 46991%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47084%num 46991%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; true; true; false; false; false; false; false; false; false; true; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 339 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 129 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46989 : Store.acc 46989%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47083%num 46989%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 31 [:: true; true; false; true; true; false; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 340 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 131 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46987 : Store.acc 46987%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47082%num 46987%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 6 [:: true; true; false; true; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 341 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 133 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46985 : Store.acc 46985%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47081%num 46985%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 31 [:: true; true; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 342 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 135 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46983 : Store.acc 46983%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47080%num 46983%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 13 [:: true; true; false; true; true; true; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 343 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 137 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46981 : Store.acc 46981%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47079%num 46981%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; true; true; true; false; false; false; false; false; false; true; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 344 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 139 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46979 : Store.acc 46979%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47078%num 46979%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 31 [:: true; true; false; true; true; true; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 345 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 141 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46977 : Store.acc 46977%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47077%num 46977%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 346 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 143 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46975 : Store.acc 46975%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47076%num 46975%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 347 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 145 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46973 : Store.acc 46973%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 47075%num 46973%num 46815%num 32 7 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; false; true; false; false; false; false; false; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 348 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 147 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46968 : Store.acc 46968%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46970%num 46968%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] 29 [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 349 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 150 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46967 : Store.acc 46967%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46969%num 46967%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] 30 [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; true; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 350 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 151 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46951 : Store.acc 46951%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46964%num 46951%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 351 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 154 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46950 : Store.acc 46950%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46963%num 46950%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 352 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 155 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46948 : Store.acc 46948%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46962%num 46948%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 353 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 157 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46946 : Store.acc 46946%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46961%num 46946%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 354 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 159 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46944 : Store.acc 46944%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46960%num 46944%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 355 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 161 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46942 : Store.acc 46942%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46959%num 46942%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 356 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 163 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46940 : Store.acc 46940%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46958%num 46940%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 357 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 165 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46938 : Store.acc 46938%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46957%num 46938%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 358 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 167 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46936 : Store.acc 46936%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46956%num 46936%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 359 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 169 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
Lemma zero_46934 : Store.acc 46934%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 apply (DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 46955%num 46934%num 46815%num 32 7 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; true; true; true; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; true] (from_nat 7 47)); try exact Logic.eq_refl.
 - exact (DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_type view).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 360 Logic.eq_refl)).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.statement_by_index 171 Logic.eq_refl)).
 - rewrite DUTFrontendOpcodeWord.DUTFrontendOpcodeWord.instruction_low. exact Opcode.
Qed.
End Actual.
End DUTFrontendOpcodeMasks1.
