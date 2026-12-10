From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTRVCMaskConditions DUTRawRegisterSource DecoderMaskProjection.
Module DUTRVCInputConditions.
Lemma fitted_mask_stable width word mask :
 LoCircuit.LoCircuit.fit (Fuint width) (andB (LoCircuit.LoCircuit.fit (Fuint width) word) mask)=
 LoCircuit.LoCircuit.fit (Fuint width) (andB word mask).
Proof.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !DecoderMaskProjection.DecoderMaskProjection.low_andB (low_low _ (leqnn width)). reflexivity.
Qed.
Lemma matches_fitted e word :
 DUTRVCMaskConditions.DUTRVCMaskConditions.matches e (LoCircuit.LoCircuit.fit (Fuint 64) word)=DUTRVCMaskConditions.DUTRVCMaskConditions.matches e word.
Proof. unfold DUTRVCMaskConditions.DUTRVCMaskConditions.matches. rewrite fitted_mask_stable. reflexivity. Qed.
Theorem actual_input_condition {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second e :
 List.In e (DUTRVCMaskConditions.DUTRVCMaskConditions.entries second) ->
 Store.acc (DUTRVCMaskConditions.DUTRVCMaskConditions.condition_node e) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 [::DUTRVCMaskConditions.DUTRVCMaskConditions.matches e (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) (ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 intro Member. rewrite (DUTRVCMaskConditions.DUTRVCMaskConditions.actual_condition view second e Member).
 destruct second.
 - change ([::DUTRVCMaskConditions.DUTRVCMaskConditions.matches e (Store.acc (48345%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))]=[::DUTRVCMaskConditions.DUTRVCMaskConditions.matches e (Store.acc (2999%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))]).
   rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view) matches_fitted. reflexivity.
 - change ([::DUTRVCMaskConditions.DUTRVCMaskConditions.matches e (Store.acc (48390%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))]=[::DUTRVCMaskConditions.DUTRVCMaskConditions.matches e (Store.acc (3388%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))]).
   rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view) matches_fitted. reflexivity.
Qed.
Print Assumptions actual_input_condition.
End DUTRVCInputConditions.
