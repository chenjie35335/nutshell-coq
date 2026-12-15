From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require WBUInstructionContract GeneralCommitObservation WBUValidTransition PipelineResetCoherence.
From NutProof Require IMCExceptionFaultOwnerBindings IMCExceptionFaultOwnerBus.
Module IMCExceptionFaultOwnerCommit.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionFaultOwnerBindings.IMCExceptionFaultOwnerBindings.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids
 LoCircuit.LoCircuit.type_env TE.vtyp.

Section Actual.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p0 older i0 s0)
 (wb:edge_view choices p1 s0 i1 s1)
 (obs:edge_view choices p2 s1 i2 s2).

(* The checker slot is occupied by this EX operation exactly when it
   advances, survives the WB flush and both samples are out of reset. *)
Theorem commit_slot :
 Store.acc 9772%num (lane_store obs) = [::
   is_zero (Store.acc 1297%num (lane_store wb)) &&
   (is_zero (Store.acc 1297%num (lane_store ex)) &&
    is_zero (Store.acc 8320%num (lane_store ex)) &&
    ~~is_zero (Store.acc 8256%num (lane_store ex)))].
Proof.
 have Valid := WBUValidTransition.WBUValidTransition.valid_transition_two_views
   choices p0 p1 older i0 s0 i1 s1 ex wb.
 have [_ R] := PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal
   choices p1 s0 i1 s1 wb.
 case Run : (is_zero (Store.acc 1297%num (lane_store wb))).
 - have Running : is_zero (Store.acc 7922%num (lane_store wb)) = true by rewrite R.
   exact (GeneralCommitObservation.reference_valid_two_views_boolean
     choices p1 p2 s0 i1 s1 i2 s2 _ wb obs Running Valid).
 - have Reset : is_zero (Store.acc 7922%num (lane_store wb)) = false by rewrite R.
   exact (GeneralCommitObservation.reference_valid_two_views_reset
     choices p1 p2 s0 i1 s1 i2 s2 wb obs Reset).
Qed.

(* On every observed commit, the WB word and event instruction have the
   same owner. The reference receives the low 32 bits, including both
   halfwords even when the first one encodes a compressed instruction. *)
Theorem committed_instruction :
 Store.acc 9772%num (lane_store obs) = [::true] ->
 is_zero (Store.acc 8256%num (lane_store ex)) = false /\
 Store.acc 7921%num (lane_store wb) = [::true] /\
 Store.acc 7920%num (lane_store wb) = low 64 (Store.acc 7678%num (lane_store ex)) /\
 Store.acc 8454%num (lane_store obs) = Store.acc 7920%num (lane_store wb) /\
 Store.acc 9773%num (lane_store obs) = low 32 (Store.acc 8454%num (lane_store obs)).
Proof.
 rewrite commit_slot. move=> H. injection H as Valid.
 move/andP: Valid=> [_ Stage].
 have Capture : is_zero (Store.acc 8256%num (lane_store ex)) = false
   by exact (negbTE (proj2 (elimT andP Stage))).
 have WB := WBUValidTransition.WBUValidTransition.valid_transition_two_views
   choices p0 p1 older i0 s0 i1 s1 ex wb.
 have Word := WBUInstructionContract.WBUInstructionContract.wbu_instruction_two_views
   choices p0 p1 older i0 s0 i1 s1 ex wb Capture.
 have Input := GeneralCommitObservation.reference_instruction_two_views_general
   choices p1 p2 s0 i1 s1 i2 s2 wb obs.
 have Event := IMCExceptionFaultOwnerBus.IMCExceptionFaultOwnerBus.event_instruction ex wb obs.
 split; first exact Capture.
 split; first by rewrite WB Stage.
 rewrite fit_uint_low in Word.
 split; first exact Word.
 split; first by rewrite Event Word.
 rewrite Input !fit_idempotent Word Event.
 rewrite -(@low_as_extract 32 _ Logic.eq_refl) !fit_uint_low.
 by rewrite (low_low _ (leqnn 64)) (low_low _ (leqnn 32)).
Qed.
End Actual.
Print Assumptions commit_slot.
Print Assumptions committed_instruction.
End IMCExceptionFaultOwnerCommit.
