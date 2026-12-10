From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTClassMaskConditions DUTRawRegisterSource DUTRVCInputConditions.
Module DUTClassInputConditions.
Lemma matches_fitted e word :
 DUTClassMaskConditions.DUTClassMaskConditions.matches e (LoCircuit.LoCircuit.fit (Fuint 64) word)=DUTClassMaskConditions.DUTClassMaskConditions.matches e word.
Proof. unfold DUTClassMaskConditions.DUTClassMaskConditions.matches. rewrite DUTRVCInputConditions.DUTRVCInputConditions.fitted_mask_stable. reflexivity. Qed.
Theorem actual_input_condition {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second e :
 List.In e (DUTClassMaskConditions.DUTClassMaskConditions.entries second) ->
 Store.acc (DUTClassMaskConditions.DUTClassMaskConditions.condition_node e) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 [::DUTClassMaskConditions.DUTClassMaskConditions.matches e (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) (ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 intro Member. rewrite (DUTClassMaskConditions.DUTClassMaskConditions.actual_condition view second e Member).
 destruct second.
 - change ([::DUTClassMaskConditions.DUTClassMaskConditions.matches e (Store.acc (48345%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))]=[::DUTClassMaskConditions.DUTClassMaskConditions.matches e (Store.acc (2999%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))]).
   rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view) matches_fitted. reflexivity.
 - change ([::DUTClassMaskConditions.DUTClassMaskConditions.matches e (Store.acc (48390%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))]=[::DUTClassMaskConditions.DUTClassMaskConditions.matches e (Store.acc (3388%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))]).
   rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view) matches_fitted. reflexivity.
Qed.
Print Assumptions actual_input_condition.
End DUTClassInputConditions.
