From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CADDWRawSourceFields DUTRVCDestinationTag DUTBitwiseDestinationControl.
Module CADDWDestinationTag.
Lemma split_rows:DUTRVCDestinationTag.DUTRVCDestinationTag.rows=take 19 DUTRVCDestinationTag.DUTRVCDestinationTag.rows++(DUTRVCDestinationTag.DUTRVCDestinationTag.condition 19,6)::drop 20 DUTRVCDestinationTag.DUTRVCDestinationTag.rows.
Proof. reflexivity. Qed.
Theorem selected_tag {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 CADDWInstructionClassDecode.CADDWInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 50303%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4 6.
Proof.
 move=>Pattern. have Guard:=CADDWRawSourceFields.CADDWRawSourceFields.rvc_guard _ Pattern.
 have Conditions:forall i,i<19 ->is_zero(Store.acc(DUTRVCDestinationTag.DUTRVCDestinationTag.condition i)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { move=>i Earlier. have No:=RVCInstructionPatterns.RVCInstructionPatterns.earlier_false 19 i _ Logic.eq_refl Earlier Guard.
   by rewrite(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_condition view i(ltn_trans Earlier (Logic.eq_refl true:19<33)))(negbTE No). }
 have Prefix:List.Forall(fun row:VarOrder.T*nat=>is_zero(Store.acc row.1(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take 19 DUTRVCDestinationTag.DUTRVCDestinationTag.rows).
 {
 apply List.Forall_cons;[exact(Conditions 0 Logic.eq_refl)|].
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
 constructor.
 }
 have Active:is_zero(Store.acc(DUTRVCDestinationTag.DUTRVCDestinationTag.condition 19)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { move/andP:Guard=>[Match _]. by rewrite(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_condition view 19 Logic.eq_refl)Match. }
 rewrite(proj2(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_priority view)).
 change(from_nat 4(DUTInstructionClassPriority.DUTInstructionClassPriority.priority DUTRVCDestinationTag.DUTRVCDestinationTag.rows(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4 6).
 by rewrite split_rows(DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.first_class _ (DUTRVCDestinationTag.DUTRVCDestinationTag.condition 19,6) _ _ Prefix Active).
Qed.
End CADDWDestinationTag.
