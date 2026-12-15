From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel DUTAdd64OutputContract.
From NutProof Require EXFunctionHistory ActualFlatEdgeView ActualRegisterLane.
Module DUTAdd64HistoryOutput.




(* The successful evaluation is recovered from the actual history.  No
   register numbers or operand values are fixed by this bridge. *)
Theorem actual_output choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 previous inputs (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states):
 Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 64 ->
 to_Zpos(Store.acc 41695%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=
 ((to_Zpos(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))+
 to_Zpos(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) mod 2^64)%Z.
Proof.
 have Observation:add64_output_observation states.
 { destruct History as
 [initial_inputs initial cycle sample result actual Initialize Evaluate
 |cycle older i0 s0 i1 s1 t origin v0 v1 Older Evaluate];
 eapply add64_output_successful_evaluation;exact Evaluate. }
 destruct Observation as[state[Root Output]].
 have Same:state=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { have Actual:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Actual. inversion Actual;reflexivity. }
 subst state. exact Output.
Qed.
Print Assumptions actual_output.
End DUTAdd64HistoryOutput.
