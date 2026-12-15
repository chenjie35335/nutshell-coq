From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CSRAIInstructionClassDecode CSRAISourceSelection DUTRVCDestinationTag DUTBitwiseDestinationControl DUTInstructionClassPriority.
Module CSRAIDestinationTag.




Lemma split_rows:DUTRVCDestinationTag.DUTRVCDestinationTag.rows=take 12 DUTRVCDestinationTag.DUTRVCDestinationTag.rows++(DUTRVCDestinationTag.DUTRVCDestinationTag.condition 12,6)::drop 13 DUTRVCDestinationTag.DUTRVCDestinationTag.rows.
Proof. reflexivity. Qed.
Theorem selected_tag {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 CSRAIInstructionClassDecode.CSRAIInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->Store.acc 50303%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4 6.
Proof.
 move=>Pattern. have Guard:=CSRAISourceSelection.CSRAISourceSelection.class_guard _ Pattern.
 have Conditions:forall i,i<12 ->is_zero(Store.acc(DUTRVCDestinationTag.DUTRVCDestinationTag.condition i)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { move=>i Earlier. have No:=RVCInstructionPatterns.RVCInstructionPatterns.earlier_false 12 i _ Logic.eq_refl Earlier Guard.
   by rewrite(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_condition view i(ltn_trans Earlier(Logic.eq_refl true:12<33)))(negbTE No). }
 have Prefix:List.Forall(fun row:VarOrder.T*nat=>is_zero(Store.acc row.1(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take 12 DUTRVCDestinationTag.DUTRVCDestinationTag.rows).
 { apply List.Forall_cons;[exact(Conditions 0 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 1 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 2 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 3 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 4 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 5 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 6 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 7 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 8 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 9 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 10 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 11 Logic.eq_refl)|].
   constructor. }
 have Active:is_zero(Store.acc(DUTRVCDestinationTag.DUTRVCDestinationTag.condition 12)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { move/andP:Guard=>[Match _]. by rewrite(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_condition view 12 Logic.eq_refl)Match. }
 rewrite(proj2(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_priority view)).
 change(from_nat 4(DUTInstructionClassPriority.DUTInstructionClassPriority.priority DUTRVCDestinationTag.DUTRVCDestinationTag.rows(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4 6).
 by rewrite split_rows(DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.first_class _ (DUTRVCDestinationTag.DUTRVCDestinationTag.condition 12,6) _ _ Prefix Active).
Qed.
End CSRAIDestinationTag.
