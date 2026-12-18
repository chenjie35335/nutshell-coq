From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortPCIBFMode CSRPortPCIBFPorts CSRPortPCFIFO
 CSRPortPCIBFPhase CSRPortPCIBFRegister CSRPortPCIBFPulse CSRPortPCIBFMuxState CSRPortPCIBFSaved
 CSRPortPCIBFOffset CSRPortPCIBFResult.
Module CSRPortPCIBFStep.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 CSRPortPCIBFMode.CSRPortPCIBFMode CSRPortPCIBFPorts.CSRPortPCIBFPorts
 CSRPortPCIBFPhase.CSRPortPCIBFPhase CSRPortPCIBFResult.CSRPortPCIBFResult
 CSRPortPCFIFO.CSRPortPCFIFO.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition transfer m x y:=
 Store.acc 86762%num y=code (evolve m x) /\
 Store.acc 86760%num y=C.fit (Fuint 3) (tag m x) /\
 Store.acc 86756%num y=put (save m x) /\
 Store.acc 86754%num y=put (save_target m x).
Lemma fit_code m:C.fit (Fuint 2) (code m)=code m.
Proof. by destruct m. Qed.
Section Pair.
Context {choices p0 p1 prev i0 s0 i1 s1}
 (v:edge_view choices p0 prev i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Theorem observed m:
 Store.acc 2%num x=[::cold x] -> cold x=false -> clear x=false -> Store.acc 86762%num x=code m ->
 transfer m x y.
Proof.
 move=> Reset Warm Clean M.
 have X:=ActualEdgeSnapshot.snap v.
 have [A [B [D E]]]:=CSRPortPCIBFRegister.CSRPortPCIBFRegister.observed v w Reset.
 have [F0 G]:=CSRPortPCIBFSaved.CSRPortPCIBFSaved.observed X Clean.
 have State:=CSRPortPCIBFMuxState.CSRPortPCIBFMuxState.observed X Clean.
 have Offset:=CSRPortPCIBFOffset.CSRPortPCIBFOffset.observed X.
 have [Op [Tag [Save Target]]]:=operation _ _ M (enabled_pc X Clean) (selectors X _ M)
   (CSRPortPCIBFPulse.CSRPortPCIBFPulse.actual X).
 rewrite Warm in A B. unfold lane_store in A,B,D,E,Op,Tag,Save,Target.
 rewrite State Op fit_code in A. rewrite Offset Tag in B.
 rewrite F0 Save in D. rewrite G Target in E.
 exact (conj A (conj B (conj D E))).
Qed.
End Pair.
Print Assumptions observed.
End CSRPortPCIBFStep.
