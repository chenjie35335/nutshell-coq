From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoRunPrefixSamples MscratchWriteOwnerZero.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot TLBExecution MemoryPayloadQueue MemoryPayloadField.
From NutFixed Require Import MemoryPayloadReplayFields MemoryPayloadTranslate.
Module MemoryPayloadLocations.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MemoryPayloadQueue MemoryPayloadField.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table TE.vtyp R.eval_module.
Local Notation result_address:=MemoryPayloadTranslate.result.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Definition failure f:=MemoryPayloadReplayFields.failure choices inputs result result_address f.
Lemma exact_failure f:field f choices tick final <-> ~failure f.
Proof.
 apply (MemoryPayloadReplayFields.exact_failure choices inputs result Run Along result_address).
 move=> st te snap initial xs past r Init Log Member.
 exact (MemoryPayloadTranslate.actual snap _ initial xs past Init Log r Member).
Qed.
Theorem iff83:lo_assert_backend_wbu_checker_checker_assert_4_83 choices tick final <-> ~failure StoreLocation.
Proof. exact (exact_failure StoreLocation). Qed.
Theorem iff86:lo_assert_backend_wbu_checker_checker_assert_1_86 choices tick final <-> ~failure LoadLocation.
Proof. exact (exact_failure LoadLocation). Qed.
End Run.
Print Assumptions iff83.
Print Assumptions iff86.
End MemoryPayloadLocations.
