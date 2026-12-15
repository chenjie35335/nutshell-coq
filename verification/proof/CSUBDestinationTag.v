From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CSUBRawSourceFields DUTRVCDestinationTag DUTBitwiseDestinationControl.
Module CSUBDestinationTag.



Lemma split_rows:NutProof.DUTRVCDestinationTag.DUTRVCDestinationTag.rows=take 14 NutProof.DUTRVCDestinationTag.DUTRVCDestinationTag.rows++(NutProof.DUTRVCDestinationTag.DUTRVCDestinationTag.condition 14,6)::drop 15 NutProof.DUTRVCDestinationTag.DUTRVCDestinationTag.rows.
Proof. reflexivity. Qed.
Theorem selected_tag {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 CSUBInstructionClassDecode.CSUBInstructionClassDecode.pattern(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 50303%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4 6.
Proof.
 move=>Pattern. have Guard:=CSUBRawSourceFields.CSUBRawSourceFields.rvc_guard _ Pattern.
 have Conditions:forall i,i<14 ->is_zero(Store.acc(NutProof.DUTRVCDestinationTag.DUTRVCDestinationTag.condition i)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { move=>i Earlier. have No:=RVCInstructionPatterns.RVCInstructionPatterns.earlier_false 14 i _ Logic.eq_refl Earlier Guard.
   by rewrite(NutProof.DUTRVCDestinationTag.DUTRVCDestinationTag.actual_condition view i(ltn_trans Earlier (Logic.eq_refl true:14<33)))(negbTE No). }
 have Prefix:List.Forall(fun row:VarOrder.T*nat=>is_zero(Store.acc row.1(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take 14 NutProof.DUTRVCDestinationTag.DUTRVCDestinationTag.rows).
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
 have Active:is_zero(Store.acc(NutProof.DUTRVCDestinationTag.DUTRVCDestinationTag.condition 14)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { move/andP:Guard=>[Match _]. by rewrite(NutProof.DUTRVCDestinationTag.DUTRVCDestinationTag.actual_condition view 14 Logic.eq_refl)Match. }
 rewrite(proj2(NutProof.DUTRVCDestinationTag.DUTRVCDestinationTag.actual_priority view)).
 change(from_nat 4(DUTInstructionClassPriority.DUTInstructionClassPriority.priority NutProof.DUTRVCDestinationTag.DUTRVCDestinationTag.rows(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4 6).
 by rewrite split_rows(DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.first_class _ (NutProof.DUTRVCDestinationTag.DUTRVCDestinationTag.condition 14,6) _ _ Prefix Active).
Qed.
End CSUBDestinationTag.
