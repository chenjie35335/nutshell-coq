From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 ActualEdgeSnapshot CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRPortEntryRegister CSRPortResetWarm CSRPortResetFacts.
From NutFixed Require Import CSRPortModeTime CSRPortModeDriver CSRPortModeLogic CSRPortModeRegisters.
From NutFixed Require Import CSRPortModeHistory.
From NutFixed Require Import CSRPortTrapXL CSRPortTrapDestination CSRPortMisaHistory
 CSRPortMisaStep CSRPortIRQPorts EventPortSources.
Module CSRPortTrapHistory.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortModeTime.CSRPortModeTime.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition destination (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) (_ y:Store.t) :=
 active y 11610%num=true -> active y 19315%num=true -> EventPortSources.EventPortSources.destination y.
Theorem actual choices inputs result :
 generated_lo_run choices inputs=Some result -> windows choices inputs destination.
Proof.
 move=> Run start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have [_ [_ High]]:=timing _ _ _ _ _ _ Run Split.
 have E0:=CSRPortModeHistory.CSRPortModeHistory.extend _ _ _ _ _ _ Trace EX.
 have First:CSRPortMisaStep.CSRPortMisaStep.saved CSRPortIRQPorts.CSRPortIRQPorts.misa_reset s0.
 { move:E0 High. generalize xs. move=> [|first oldtail] E0 High.
   - exact (CSRPortMisaHistory.CSRPortMisaHistory.prefix _ _ _ i0 [::] _ Init High E0).
   exact (CSRPortMisaHistory.CSRPortMisaHistory.prefix _ _ _ first (rcons oldtail i0) _ Init High E0). }
 have [Saved1 _]:=CSRPortMisaHistory.CSRPortMisaHistory.keep _ _ _ _ _ First Mid.
 have Hist:=proj2 (CSRPortMisaHistory.CSRPortMisaHistory.keep _ _ _ _ _ Saved1 WB) _ (view_root u).
 have Mode:CSRPortTrapXL.CSRPortTrapXL.rv64 (C.current_values (view_state u)) by rewrite /CSRPortTrapXL.CSRPortTrapXL.rv64 Hist.
 move=> Live Fault. exact (CSRPortTrapDestination.CSRPortTrapDestination.actual (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u) Mode Live Fault).
Qed.
Print Assumptions actual.
End CSRPortTrapHistory.
