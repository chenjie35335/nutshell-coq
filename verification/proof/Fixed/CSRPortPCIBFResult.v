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
From NutFixed Require Import CSRPortPCIBFMode CSRPortPCIBFPorts CSRPortPCIBFForecast CSRPortPCFIFO.
Module CSRPortPCIBFResult.
Import CheckerRows.CheckerRows CSRPortPCIBFPorts.CSRPortPCIBFPorts
 CSRPortPCIBFMode.CSRPortPCIBFMode CSRPortPCIBFForecast.CSRPortPCIBFForecast.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition successor m s:=match m with
 | Idle=>normal s 81781%num
 | Extra=>opt s 86878%num (Store.acc 81779%num s)
   (opt s 86792%num (inc (put (extra s)) 2) (inc (put (extra s)) 4))
 | Wait=>inc (Store.acc 86756%num s) 4
 | Jump=>Store.acc 86754%num s
 end.
Section Edge.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem pair m:Store.acc 86762%num s=code m ->
 CSRPortPCFIFO.CSRPortPCFIFO.clear s=false ->
 Store.acc 86767%num s=put (record_pc m s) /\
 Store.acc 86766%num s=put (successor m s).
Proof.
 move=> M Clean. have PC:=current_pc snap _ M Clean.
 have [A [B [D E]]]:=selectors snap _ M.
 split;first exact PC.
 rewrite (proj2 (predicted snap Clean)) /guess /normal /opt A B D E PC.
 by destruct m.
Qed.
End Edge.
Print Assumptions pair.
End CSRPortPCIBFResult.
