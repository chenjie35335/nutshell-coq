From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane ScoreboardCoverageBase
 ScoreboardEXWriterOrigin DUTIssueControlContract ParameterizedRFTransitionCone.
Module ScoreboardResidentWriterView.



Lemma fit_one_nonzero word : is_zero (firrtl.LoCircuit.LoCircuit.fit (Fuint 1) word) = false ->
 firrtl.LoCircuit.LoCircuit.fit (Fuint 1) word = [::true].
Proof.
 have Width : size (firrtl.LoCircuit.LoCircuit.fit (Fuint 1) word) = 1.
 { by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 move: Width. generalize (firrtl.LoCircuit.LoCircuit.fit (Fuint 1) word) => normalized.
 destruct normalized as [|b [|c rest]]; cbn; move=> Width Nonzero; try discriminate Width.
 destruct b; [reflexivity | discriminate Nonzero].
Qed.
Theorem resident_ex_observations {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) index :
 ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer
   (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (7680%num) (7588%num) (7586%num) index ->
 Store.acc (8009%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true] /\
 Store.acc (7963%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true] /\
 Store.acc (7962%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = from_nat 5 index.
Proof.
 move=> [Live [Raw Dest]].
 rewrite (ScoreboardEXWriterOrigin.ScoreboardEXWriterOrigin.ex_valid_observed view)
   (DUTIssueControlContract.DUTIssueControlContract.observed_wen view)
   (DUTIssueControlContract.DUTIssueControlContract.observed_dest view).
 split; first exact (fit_one_nonzero _ Live).
 split; [exact (fit_one_nonzero _ Raw) | exact Dest].
Qed.
Print Assumptions resident_ex_observations.
End ScoreboardResidentWriterView.
