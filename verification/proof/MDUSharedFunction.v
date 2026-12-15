From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require MDUInputPortFacts EXFunctionRawRoute DUTIssueControlContract ParameterizedRFTransitionCone.
Module MDUSharedFunction.
Theorem actual_function {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 rewrite(MDUInputPortFacts.MDUInputPortFacts.actual_function view)
 (EXFunctionRawRoute.EXFunctionRawRoute.observed_function _ _ _ _ _ view)
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent
 (DUTIssueControlContract.DUTIssueControlContract.observed_func view). reflexivity.
Qed.
Print Assumptions actual_function.
End MDUSharedFunction.
