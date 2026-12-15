From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CRegisterAddReferenceExclusion ReferenceSLLWGuardExclusion ReferenceInstructionNormalization DecoderMaskProjection.
Module IMCExistingArithmeticRows.


Inductive operation:=CADDI|CLI|CLUI|CSRLI|CSRAI|CANDI|CSLLI|CMV|CADD.
Definition row op:=match op with CADDI=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26383|CLI=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26604|CLUI=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26510|CSRLI=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26061|CSRAI=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25944|CANDI=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25830|CSLLI=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26176|CMV=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25755|CADD=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25679 end.
Definition guard op:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id(row op).
Definition operations:=[::CADDI;CLI;CLUI;CSRLI;CSRAI;CANDI;CSLLI;CMV;CADD].
Lemma row_member op:List.In(row op)ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Proof. destruct op;unfold row,ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;repeat first[left;reflexivity|right]. Qed.
Lemma member op:List.In op operations.
Proof. destruct op;cbn[operations];repeat first[left;reflexivity|right]. Qed.
Definition certificate op:=
 (low 2(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(row op))==ones 2)&&(low 2(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32(row op))!=ones 2)&&
 (andB(zeros 32)(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(row op))!=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32(row op))&&
 (andB(from_nat 32 19)(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(row op))!=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32(row op)).
Lemma certificates:all certificate operations=true.
Proof. vm_compute;reflexivity. Qed.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem active_fields op:
 is_zero(Store.acc(guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 low 2(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))!=ones 2.
Proof.
 move=>Active.
 have Cert:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ certificates(member op).
 move/andP:Cert=>[/andP[/andP[/eqP Mask Different]Zero]Blocked].
 have Compare:=CRegisterAddReferenceExclusion.CRegisterAddReferenceExclusion.compare_active view(row op)(row_member op)Active.
 have Match:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(row op)view(row_member op)Compare.
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view. cbn zeta in Decode.
 case Valid:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Decode.
 - rewrite Decode in Match. cbn[low]in Match. rewrite Match eqxx in Zero. discriminate Zero.
 - case Denied:(ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode.
   + rewrite Decode in Match. change(andB(from_nat 32 19)(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(row op))=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32(row op))in Match.
     rewrite Match eqxx in Blocked. discriminate Blocked.
   + split;first exact Valid.
     rewrite Decode in Match.
     have Low:=f_equal(low 2)Match.
     rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB(low_low _ (Logic.eq_refl true:2<=32))Mask in Low.
     have Keep:=andB1(low 2(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))). rewrite size_low in Keep.
     rewrite Keep in Low. by rewrite Low.
Qed.
End Actual.
End IMCExistingArithmeticRows.
