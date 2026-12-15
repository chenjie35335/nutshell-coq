From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceBitwiseGuardExclusion ReferenceBranchSelection MemoryZeroStoreInstruction FenceInstruction RFPhaseMixedMAllCAddiwTrace.
Module IMSelectedStructuralGPRCases.






Definition structural_rows:seq NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_row := [::NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30269;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30795;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30547;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30298;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28098].
Definition cases(store:Store.t):Prop:=(exists n,n<6 /\is_zero(Store.acc(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.guard n)store)=false) \/
 FenceInstruction.FenceInstruction.ordinary_fence_pattern(Store.acc 14936%num store) \/
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num store).
Theorem actual_cases {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)row:
 List.In row structural_rows ->is_zero(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id row)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->cases(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Member Active. cbn[structural_rows List.In]in Member.
 destruct Member as[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|Absent]]]]]]]]]]];last contradiction.

 - subst row.
   left. exists 0. split;first reflexivity. exact Active.
 - subst row.
   left. exists 1. split;first reflexivity. exact Active.
 - subst row.
   left. exists 2. split;first reflexivity. exact Active.
 - subst row.
   left. exists 3. split;first reflexivity. exact Active.
 - subst row.
   left. exists 4. split;first reflexivity. exact Active.
 - subst row.
   left. exists 5. split;first reflexivity. exact Active.
 - subst row.
   have Pattern:=NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30269 view ltac:(unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 80 right;left;reflexivity)Active.
   right;left. exists 0. split;first reflexivity. exact Pattern.
 - subst row.
   have Pattern:=NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30795 view ltac:(unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 85 right;left;reflexivity)Active.
   right;right. exists 0. split;first reflexivity. exact Pattern.
 - subst row.
   have Pattern:=NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30547 view ltac:(unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 84 right;left;reflexivity)Active.
   right;right. exists 1. split;first reflexivity. exact Pattern.
 - subst row.
   have Pattern:=NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30298 view ltac:(unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 83 right;left;reflexivity)Active.
   right;right. exists 2. split;first reflexivity. exact Pattern.
 - subst row.
   have Pattern:=NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28098 view ltac:(unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 62 right;left;reflexivity)Active.
   right;right. exists 3. split;first reflexivity. exact Pattern.
Qed.
Theorem branches_allowed k before after n:n<6 ->is_zero(Store.acc(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.guard n)after)=false ->NutProof.RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.allowed k before after.
Proof. move=>Bound Active. do 12 left. right. exists n. exact(conj Bound Active). Qed.
Theorem fence_allowed k before after:FenceInstruction.FenceInstruction.ordinary_fence_pattern(Store.acc 14936%num after) ->NutProof.RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.allowed k before after.
Proof. move=>Pattern. do 2 left. right. exact Pattern. Qed.
Print Assumptions actual_cases.
End IMSelectedStructuralGPRCases.
