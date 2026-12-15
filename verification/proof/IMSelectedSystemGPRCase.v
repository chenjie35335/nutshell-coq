From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceBitwiseGuardExclusion ReferenceMemoryInstructionView ReferenceRFStandardSourceLeaves RFPhaseMixedMAllCAddiwTrace.
Module IMSelectedSystemGPRCase.





Definition row(breakpoint:bool):=if breakpoint then ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30289 else ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30276.
Lemma member breakpoint:List.In(row breakpoint)ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Proof. destruct breakpoint;unfold row,ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;[do 82 right|do 81 right];left;reflexivity. Qed.
Lemma mask_ones breakpoint:ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32(row breakpoint)=ones 32.
Proof. destruct breakpoint;reflexivity. Qed.
Theorem selected_fields {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)breakpoint:
 is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id(row breakpoint))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 extract 1 0(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] /\extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5.
Proof.
 move=>Active.
 have Pattern:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern(row breakpoint)view(member breakpoint)ltac:(destruct breakpoint;exact Active).
 have Shape:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view.
 case Valid:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Shape.
 - rewrite Shape in Pattern. destruct breakpoint;vm_compute in Pattern;discriminate Pattern.
 - case Blocked:(is_zero(Store.acc 41233%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Shape.
   + rewrite Shape in Pattern. destruct breakpoint;vm_compute in Pattern;discriminate Pattern.
   + rewrite Shape mask_ones(low_low _ (leqnn 32))in Pattern.
     have And:=andB1(low 32(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))). rewrite size_low in And.
     rewrite And in Pattern. split.
     * rewrite -(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 1 0 32(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))Logic.eq_refl)Pattern.
       destruct breakpoint;reflexivity.
     * rewrite -(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))Logic.eq_refl)Pattern.
       destruct breakpoint;reflexivity.
Qed.
(* The GPR endpoint can close these two dispatch cases directly by structural
   rd0 hold. No trap matching or extra privilege assumption is needed. *)
Theorem selected_allowed {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k before breakpoint:
 is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id(row breakpoint))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.allowed k before(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Selected. do 38 left. right;right;right;right;right;right.
 exact(selected_fields view breakpoint Selected).
Qed.
Print Assumptions selected_allowed.
End IMSelectedSystemGPRCase.
