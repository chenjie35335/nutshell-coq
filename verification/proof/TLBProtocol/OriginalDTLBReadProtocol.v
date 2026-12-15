From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane.
From NutTLBProtocol Require Import ProtocolBindings ProtocolTypes ProtocolConnections ProtocolDRead ProtocolDRegs.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane ProtocolDRegs.ProtocolDRegs.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
From NutProof Require Import OriginalX0Assertion RFInitializationBase.
From NutTLBProtocol Require Import ProtocolRun ProtocolDEdge ProtocolDObservation ProtocolDAssertions.
Import ProtocolRun.ProtocolRun ProtocolDEdge.ProtocolDEdge
 ProtocolDObservation.ProtocolDObservation ProtocolDAssertions.ProtocolDAssertions.
Module OriginalDTLBReadProtocol.
Definition supported_run := supported response_ok.
Theorem run_safe choices inputs result :
 generated_lo_run choices inputs = Some result -> supported_run choices inputs ->
 exists state, C.state_at [::] (C.final_state result) = Some state /\ safe (C.current_values state).
Proof.
 apply (final_safe choices inputs result response_ok recorded safe).
 - move=> initial Initialize.
   have [state [Root [Current Next]]] := RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
    choices F.Initial 1 [::lo_module_0] 0%num [::] [::]
    (head (C.zero_sample lo_module_0_ports) (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))
    initial lo_module_0_ports lo_module_0_stmts (4227%num) 1 (3624%num)
    r4227_decl_prefix r4227_decl_suffix x0_top_lookup r4227_decl_split r4227_decl_after r4227_pending_frame Initialize.
   exists state. split; first exact Root.
   split; left; [exact Current|exact Next].
 - move=> phase previous sample states view. exact (next_recorded view).
 - move=> phase previous sample states view old. exact (current_safe view old).
Qed.
Theorem generated_assert0 choices inputs result :
 generated_lo_run choices inputs = Some result -> supported_run choices inputs ->
 lo_assert_dtlb_tlbExec_assert_2_0 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Protocol. have [state [Root Safe]] := run_safe _ _ _ Run Protocol.
 exact (check0 choices (R.observation_phase inputs) (C.final_state result) state Root Safe).
Qed.
Print Assumptions generated_assert0.
Theorem generated_assert1 choices inputs result :
 generated_lo_run choices inputs = Some result -> supported_run choices inputs ->
 lo_assert_dtlb_tlbExec_assert_1_1 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Protocol. have [state [Root Safe]] := run_safe _ _ _ Run Protocol.
 exact (check1 choices (R.observation_phase inputs) (C.final_state result) state Root Safe).
Qed.
Print Assumptions generated_assert1.
Theorem generated_assert2 choices inputs result :
 generated_lo_run choices inputs = Some result -> supported_run choices inputs ->
 lo_assert_dtlb_tlbExec_assert_2 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Protocol. have [state [Root Safe]] := run_safe _ _ _ Run Protocol.
 exact (check2 choices (R.observation_phase inputs) (C.final_state result) state Root Safe).
Qed.
Print Assumptions generated_assert2.
End OriginalDTLBReadProtocol.
