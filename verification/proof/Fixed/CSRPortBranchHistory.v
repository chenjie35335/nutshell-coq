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
From NutFixed Require CSRPortBranchWalk CSRPortBranchArm CSRPortOffsetSelect CSRPortReturnSource CSRPortAlignHistory.
Module CSRPortBranchHistory.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortModeTime.CSRPortModeTime.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition resume y:=
 active y 11610%num=true -> active y 19315%num=false -> active y 19530%num=false ->
 active y 45344%num=true -> active y 45354%num=false -> lsb (Store.acc 21041%num y)=false.
Definition source (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) (_ y:Store.t):=resume y.
Definition matched (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) (_ y:Store.t):=
 active y 11610%num=true -> CSRPortAlignHistory.CSRPortAlignHistory.matched y.
Theorem fields choices inputs result : generated_lo_run choices inputs=Some result ->
 windows choices inputs source -> windows choices inputs CSRPortBranchWalk.CSRPortBranchWalk.source.
Proof.
 move=> Run Raw start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 split.
 - move=> Live Good Jump. apply (CSRPortBranchArm.CSRPortBranchArm.derived SU Live).
   move=> Ret Legal.
   have Src:=CSRPortReturnSource.CSRPortReturnSource.sepc SU Live Good Ret.
   have Low:=Raw _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Live Good Jump Ret Legal.
   change (Store.acc 13541%num (lane_store u)=C.fit (Fuint 64) (Store.acc 21041%num (lane_store u))) in Src.
   change (lsb (Store.acc 13541%num (lane_store u))=false).
   by rewrite Src CSRPortPCParity.CSRPortPCParity.fit Low.
 move=> Live Raised.
 have Mode:=CSRPortTrapHistory.CSRPortTrapHistory.actual _ _ _ Run _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Live Raised.
 exact (CSRPortTrapLow.CSRPortTrapLow.aligned SU Mode).
Qed.
Theorem derive choices inputs result : generated_lo_run choices inputs=Some result ->
 windows choices inputs source ->
 windows choices inputs CSRPortEpcHistory.CSRPortEpcHistory.required /\ windows choices inputs matched.
Proof.
 move=> Run Raw.
 have H:=CSRPortBranchWalk.CSRPortBranchWalk.walk _ _ _ Run (fields _ _ _ Run Raw).
 split.
 - move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB _ _ _ _.
   have [_ Bit]:=H _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
   exact (proj2 (CSRPortBranchWalk.CSRPortBranchWalk.index _) (CSRPortPCParity.CSRPortPCParity.current u Bit)).
 move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Live.
 have [_ Bit]:=H _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB.
 have PC:=CSRPortPCParity.CSRPortPCParity.current u Bit.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 split;first (move=> X; exact (Logic.eq_trans PC (Logic.eq_sym (CSRPortOffsetSelect.CSRPortOffsetSelect.actual SU 65191%num ltac:(vm_compute;reflexivity) Live X)))).
 split;first (move=> X _; exact (Logic.eq_trans PC (Logic.eq_sym (CSRPortOffsetSelect.CSRPortOffsetSelect.actual SU 65014%num ltac:(vm_compute;reflexivity) Live X)))).
 split;first (move=> X _; exact (Logic.eq_trans PC (Logic.eq_sym (CSRPortOffsetSelect.CSRPortOffsetSelect.actual SU 64988%num ltac:(vm_compute;reflexivity) Live X)))).
 split;first (move=> X _; exact (Logic.eq_trans PC (Logic.eq_sym (CSRPortOffsetSelect.CSRPortOffsetSelect.actual SU 64962%num ltac:(vm_compute;reflexivity) Live X)))).
 split;first (move=> X _; exact (Logic.eq_trans PC (Logic.eq_sym (CSRPortOffsetSelect.CSRPortOffsetSelect.actual SU 64936%num ltac:(vm_compute;reflexivity) Live X)))).
 split;first (move=> X _; exact (Logic.eq_trans PC (Logic.eq_sym (CSRPortOffsetSelect.CSRPortOffsetSelect.actual SU 64910%num ltac:(vm_compute;reflexivity) Live X)))).
 move=> X _. exact (Logic.eq_trans PC (Logic.eq_sym (CSRPortOffsetSelect.CSRPortOffsetSelect.actual SU 64884%num ltac:(vm_compute;reflexivity) Live X))).
Qed.
Print Assumptions derive.
End CSRPortBranchHistory.
