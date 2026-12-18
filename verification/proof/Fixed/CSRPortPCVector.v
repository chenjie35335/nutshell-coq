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
From NutFixed Require Import CSRPortModeTime CSRPortParity PCPortCursor PCPortReference PCPortRegisters RFPortJointPC.
From NutFixed Require CSRPortPCParity CSRPortTrapHistory CSRPortTrapLow CSRPortEpcHistory.
Module CSRPortPCVector.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortModeTime.CSRPortModeTime.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition branch y:=
 active y 11610%num=true -> active y 19315%num=false ->
 active y 19530%num=false -> lsb (Store.acc 19528%num y)=false.
Definition source (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) (_ y:Store.t):=branch y.
Definition target (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) (_ y:Store.t):=
 lsb (Store.acc 19147%num y)=false.
Theorem even choices inputs result : generated_lo_run choices inputs=Some result ->
 windows choices inputs source -> windows choices inputs target.
Proof.
 move=> Run Branch.
 have X:windows choices inputs CSRPortPCParity.CSRPortPCParity.source.
 { move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Live.
   split;first exact (Branch _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Live).
   move=> Raised.
   have Mode:=CSRPortTrapHistory.CSRPortTrapHistory.actual _ _ _ Run _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Live Raised.
   exact (CSRPortTrapLow.CSRPortTrapLow.aligned (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u) Mode). }
 move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 exact (CSRPortPCParity.CSRPortPCParity.current u
   (CSRPortPCParity.CSRPortPCParity.walk _ _ _ Run X _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB)).
Qed.
Theorem origin choices inputs : windows choices inputs target ->
 windows choices inputs CSRPortEpcHistory.CSRPortEpcHistory.required.
Proof.
 move=> E start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB _ _ _ _.
 have Low:=E _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 unfold target in Low. move:Low. by case:(Store.acc 19147%num (lane_store u)).
Qed.
Print Assumptions even.
Print Assumptions origin.
End CSRPortPCVector.
