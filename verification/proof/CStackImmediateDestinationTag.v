From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CStackImmediateSourceTags DUTRVCDestinationTag DUTBitwiseDestinationControl.
Module CStackImmediateDestinationTag.






Definition tag op:=match op with CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI4SPN=>7|CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.O.CADDI16SP=>9 end.
Lemma split_rows op:DUTRVCDestinationTag.DUTRVCDestinationTag.rows=take(CStackImmediateSourceTags.CStackImmediateSourceTags.row op)DUTRVCDestinationTag.DUTRVCDestinationTag.rows++(DUTRVCDestinationTag.DUTRVCDestinationTag.condition(CStackImmediateSourceTags.CStackImmediateSourceTags.row op),tag op)::drop(CStackImmediateSourceTags.CStackImmediateSourceTags.row op).+1 DUTRVCDestinationTag.DUTRVCDestinationTag.rows.
Proof. destruct op;reflexivity. Qed.
Theorem selected_tag{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CStackImmediateCaptureDecode.CStackImmediateCaptureDecode.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->Store.acc 50303%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(tag op).
Proof.
 move=>Pattern. have Guard:=CStackImmediateSourceTags.CStackImmediateSourceTags.class_pattern op _ Pattern.
 have Bound:CStackImmediateSourceTags.CStackImmediateSourceTags.row op<33 by destruct op.
 have Conditions:forall i,i<CStackImmediateSourceTags.CStackImmediateSourceTags.row op ->is_zero(Store.acc(DUTRVCDestinationTag.DUTRVCDestinationTag.condition i)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { move=>i Earlier. have No:=RVCInstructionPatterns.RVCInstructionPatterns.earlier_false _ i _ Bound Earlier Guard.
   by rewrite(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_condition view i(ltn_trans Earlier Bound))(negbTE No). }
 have Prefix:List.Forall(fun row:VarOrder.T*nat=>is_zero(Store.acc row.1(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(CStackImmediateSourceTags.CStackImmediateSourceTags.row op)DUTRVCDestinationTag.DUTRVCDestinationTag.rows).
 { destruct op;first constructor.
 apply List.Forall_cons;[exact(Conditions 0 Logic.eq_refl)|].
 apply List.Forall_cons;[exact(Conditions 1 Logic.eq_refl)|].
 apply List.Forall_cons;[exact(Conditions 2 Logic.eq_refl)|].
 apply List.Forall_cons;[exact(Conditions 3 Logic.eq_refl)|].
 apply List.Forall_cons;[exact(Conditions 4 Logic.eq_refl)|].
 apply List.Forall_cons;[exact(Conditions 5 Logic.eq_refl)|].
 apply List.Forall_cons;[exact(Conditions 6 Logic.eq_refl)|].
 apply List.Forall_cons;[exact(Conditions 7 Logic.eq_refl)|].
 apply List.Forall_cons;[exact(Conditions 8 Logic.eq_refl)|].
 constructor. }
 have Active:is_zero(Store.acc(DUTRVCDestinationTag.DUTRVCDestinationTag.condition(CStackImmediateSourceTags.CStackImmediateSourceTags.row op))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { move/andP:Guard=>[Match _]. by rewrite(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_condition view _ Bound)Match. }
 rewrite(proj2(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_priority view)).
 change(from_nat 4(DUTInstructionClassPriority.DUTInstructionClassPriority.priority DUTRVCDestinationTag.DUTRVCDestinationTag.rows(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(tag op)).
 by rewrite(split_rows op)(DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.first_class _ (DUTRVCDestinationTag.DUTRVCDestinationTag.condition(CStackImmediateSourceTags.CStackImmediateSourceTags.row op),tag op) _ _ Prefix Active).
Qed.
End CStackImmediateDestinationTag.
