From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CSUBRawSourceFields DUTRVCDestinationTag DUTBitwiseDestinationControl.
Module CSUBDestinationTag.
Module B:=DUTRVCDestinationTag.DUTRVCDestinationTag.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Lemma split_rows:B.rows=take 14 B.rows++(B.condition 14,6)::drop 15 B.rows.
Proof. reflexivity. Qed.
Theorem selected_tag {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 CSUBInstructionClassDecode.CSUBInstructionClassDecode.pattern(Store.acc 3388%num(L.lane_store view)) ->
 Store.acc 50303%num(L.lane_store view)=from_nat 4 6.
Proof.
 move=>Pattern. have Guard:=CSUBRawSourceFields.CSUBRawSourceFields.rvc_guard _ Pattern.
 have Conditions:forall i,i<14 ->is_zero(Store.acc(B.condition i)(L.lane_store view))=true.
 { move=>i Earlier. have No:=RVCInstructionPatterns.RVCInstructionPatterns.earlier_false 14 i _ Logic.eq_refl Earlier Guard.
   by rewrite(B.actual_condition view i(ltn_trans Earlier (Logic.eq_refl true:14<33)))(negbTE No). }
 have Prefix:List.Forall(fun row:VarOrder.T*nat=>is_zero(Store.acc row.1(L.lane_store view))=true)(take 14 B.rows).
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
 constructor.
 }
 have Active:is_zero(Store.acc(B.condition 14)(L.lane_store view))=false.
 { move/andP:Guard=>[Match _]. by rewrite(B.actual_condition view 14 Logic.eq_refl)Match. }
 rewrite(proj2(B.actual_priority view)).
 change(from_nat 4(DUTInstructionClassPriority.DUTInstructionClassPriority.priority B.rows(L.lane_store view))=from_nat 4 6).
 by rewrite split_rows(DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.first_class _ (B.condition 14,6) _ _ Prefix Active).
Qed.
End CSUBDestinationTag.
