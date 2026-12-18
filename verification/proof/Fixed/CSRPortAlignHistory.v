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
From NutFixed Require CSRPortParity CSRPortAlignEvidence CSRPortTvalPrior.
Module CSRPortAlignHistory.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortModeTime.CSRPortModeTime.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition matched s :=
 (active s 65191%num=true -> lsb (Store.acc 19147%num s)=lsb (Store.acc 52564%num s)) /\
 (active s 65014%num=true -> active s 65028%num=true -> lsb (Store.acc 19147%num s)=lsb (Store.acc 52564%num s)) /\
 (active s 64988%num=true -> active s 65004%num=true -> lsb (Store.acc 19147%num s)=lsb (Store.acc 52564%num s)) /\
 (active s 64962%num=true -> active s 64978%num=true -> lsb (Store.acc 19147%num s)=lsb (Store.acc 52564%num s)) /\
 (active s 64936%num=true -> active s 64952%num=true -> lsb (Store.acc 19147%num s)=lsb (Store.acc 52564%num s)) /\
 (active s 64910%num=true -> active s 64926%num=true -> lsb (Store.acc 19147%num s)=lsb (Store.acc 52564%num s)) /\
 (active s 64884%num=true -> active s 64900%num=true -> lsb (Store.acc 19147%num s)=lsb (Store.acc 52564%num s)). 
Definition reduced (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) (_ y:Store.t) :=
 matched y -> CSRPortTvalPrior.CSRPortTvalPrior.aligned y.
Theorem actual choices inputs result :
 generated_lo_run choices inputs=Some result -> windows choices inputs reduced.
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
 have Bit:extract 2 2 (Store.acc 20533%num (C.current_values (view_state u)))=[::true] by rewrite Hist.
 move=> [H0 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
 apply (CSRPortAlignEvidence.CSRPortAlignEvidence.actual (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u) Bit).
 unfold CSRPortAlignEvidence.CSRPortAlignEvidence.taken. repeat split.
 - move=> A. exact (CSRPortParity.CSRPortParity.even _ _ (H0 A)).
 - move=> A B. exact (CSRPortParity.CSRPortParity.even _ _ (H2 A B)).
 - move=> A B. exact (CSRPortParity.CSRPortParity.even _ _ (H3 A B)).
 - move=> A B. exact (CSRPortParity.CSRPortParity.even _ _ (H4 A B)).
 - move=> A B. exact (CSRPortParity.CSRPortParity.even _ _ (H5 A B)).
 - move=> A B. exact (CSRPortParity.CSRPortParity.even _ _ (H6 A B)).
 - move=> A B. exact (CSRPortParity.CSRPortParity.even _ _ (H7 A B)).
Qed.
Print Assumptions actual.
End CSRPortAlignHistory.
