From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceBitwiseGuardExclusion ReferenceMemoryInstructionView ReferenceRFStandardSourceLeaves RFPhaseMixedMAllCAddiwTrace.
Module IMSelectedSystemGPRCase.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module M:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module Legacy:=RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.
Definition row(breakpoint:bool):=if breakpoint then B.row_30289 else B.row_30276.
Lemma member breakpoint:List.In(row breakpoint)B.all_rows.
Proof. destruct breakpoint;unfold row,B.all_rows;[do 82 right|do 81 right];left;reflexivity. Qed.
Lemma mask_ones breakpoint:M.mask32(row breakpoint)=ones 32.
Proof. destruct breakpoint;reflexivity. Qed.
Theorem selected_fields {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)breakpoint:
 is_zero(Store.acc(B.class_id(row breakpoint))(A.lane_store view))=false ->
 extract 1 0(Store.acc 9773%num(A.lane_store view))=[::true;true] /\extract 11 7(Store.acc 9773%num(A.lane_store view))=zeros 5.
Proof.
 move=>Active.
 have Pattern:=M.selected_pattern(row breakpoint)view(member breakpoint)ltac:(destruct breakpoint;exact Active).
 have Shape:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view.
 case Valid:(is_zero(Store.acc 9772%num(A.lane_store view)))in Shape.
 - rewrite Shape in Pattern. destruct breakpoint;vm_compute in Pattern;discriminate Pattern.
 - case Blocked:(is_zero(Store.acc 41233%num(A.lane_store view)))in Shape.
   + rewrite Shape in Pattern. destruct breakpoint;vm_compute in Pattern;discriminate Pattern.
   + rewrite Shape mask_ones(low_low _ (leqnn 32))in Pattern.
     have And:=andB1(low 32(Store.acc 9773%num(A.lane_store view))). rewrite size_low in And.
     rewrite And in Pattern. split.
     * rewrite -(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 1 0 32(Store.acc 9773%num(A.lane_store view))Logic.eq_refl)Pattern.
       destruct breakpoint;reflexivity.
     * rewrite -(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32(Store.acc 9773%num(A.lane_store view))Logic.eq_refl)Pattern.
       destruct breakpoint;reflexivity.
Qed.
(* The GPR endpoint can close these two dispatch cases directly by structural
   rd0 hold. No trap matching or extra privilege assumption is needed. *)
Theorem selected_allowed {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)k before breakpoint:
 is_zero(Store.acc(B.class_id(row breakpoint))(A.lane_store view))=false ->Legacy.allowed k before(A.lane_store view).
Proof.
 move=>Selected. do 38 left. right;right;right;right;right;right.
 exact(selected_fields view breakpoint Selected).
Qed.
Print Assumptions selected_allowed.
End IMSelectedSystemGPRCase.
