From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerSnapshot MemoryDataHistory
 MemoryDataQueueDataCapture MemoryDataQueueDataChecker.
Module StoreDataFlow.
Module D:=MemoryDataQueueDataCapture.MemoryDataQueueDataCapture.
Module B:=MemoryDataQueueDataChecker.MemoryDataQueueDataChecker.
Module H:=MemoryDataHistory.MemoryDataHistory.
Module C:=LoCircuit.LoCircuit.
Definition supported choices inputs :=
 exists a b word, H.trace choices inputs (D.source a b word)
    (fun s=>H.response false s /\ B.decoded a b word s).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Theorem verified choices inputs result :
 generated_lo_run choices inputs = Some result -> supported choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_6_81 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run [a [b [word History]]].
 have [prior [Root [[[_ [_ [Empty Active]]] Dec] Value]]] :=
   D.report a b word (B.decoded a b word) choices inputs result Run History.
 have [state [te Snap]] := CheckerSnapshot.CheckerSnapshot.observed choices inputs result Run.
 rewrite (CheckerSnapshot.CheckerSnapshot.root Snap) in Root. have Same := Some_inj Root. subst prior.
 apply (B.checked Snap a b word Dec Active).
 change (is_zero (Store.acc 10976%num (C.current_values state)) = false) in Empty.
 by rewrite (B.mux_value Snap) Empty Value /D.sent ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
End StoreDataFlow.
Definition store_data_bypass := StoreDataFlow.supported.
Theorem store_data_at_observation choices inputs result :
 generated_lo_run choices inputs = Some result -> store_data_bypass choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_6_81 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof. exact (StoreDataFlow.verified choices inputs result). Qed.
Print Assumptions store_data_at_observation.
