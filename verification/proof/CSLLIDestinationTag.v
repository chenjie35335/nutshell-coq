From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CSLLIInstructionClassDecode CSLLISourceSelection DUTRVCDestinationTag DUTBitwiseDestinationControl DUTInstructionClassPriority.
Module CSLLIDestinationTag.




Lemma split_rows:DUTRVCDestinationTag.DUTRVCDestinationTag.rows=take 23 DUTRVCDestinationTag.DUTRVCDestinationTag.rows++(DUTRVCDestinationTag.DUTRVCDestinationTag.condition 23,2)::drop 24 DUTRVCDestinationTag.DUTRVCDestinationTag.rows.
Proof. reflexivity. Qed.
Theorem selected_tag {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 CSLLIInstructionClassDecode.CSLLIInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->Store.acc 50303%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4 2.
Proof.
 move=>Pattern. have Guard:=CSLLISourceSelection.CSLLISourceSelection.class_guard _ Pattern.
 have Conditions:forall i,i<23 ->is_zero(Store.acc(DUTRVCDestinationTag.DUTRVCDestinationTag.condition i)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { move=>i Earlier. have No:=RVCInstructionPatterns.RVCInstructionPatterns.earlier_false 23 i _ Logic.eq_refl Earlier Guard.
   by rewrite(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_condition view i(ltn_trans Earlier(Logic.eq_refl true:23<33)))(negbTE No). }
 have Prefix:List.Forall(fun row:VarOrder.T*nat=>is_zero(Store.acc row.1(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take 23 DUTRVCDestinationTag.DUTRVCDestinationTag.rows).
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
   apply List.Forall_cons;[exact(Conditions 12 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 13 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 14 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 15 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 16 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 17 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 18 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 19 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 20 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 21 Logic.eq_refl)|].
   apply List.Forall_cons;[exact(Conditions 22 Logic.eq_refl)|].
   constructor. }
 have Active:is_zero(Store.acc(DUTRVCDestinationTag.DUTRVCDestinationTag.condition 23)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { move/andP:Guard=>[Match _]. by rewrite(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_condition view 23 Logic.eq_refl)Match. }
 rewrite(proj2(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_priority view)).
 change(from_nat 4(DUTInstructionClassPriority.DUTInstructionClassPriority.priority DUTRVCDestinationTag.DUTRVCDestinationTag.rows(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4 2).
 by rewrite split_rows(DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.first_class _ (DUTRVCDestinationTag.DUTRVCDestinationTag.condition 23,2) _ _ Prefix Active).
Qed.
End CSLLIDestinationTag.
