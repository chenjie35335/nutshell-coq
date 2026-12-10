From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceIMActualSelection ReferenceBitwiseGuardExclusion ReferenceBranchSelection MemoryZeroStoreInstruction FenceInstruction RFPhaseMixedMAllCAddiwTrace.
Module IMSelectedStructuralGPRCases.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module M:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module Branch:=ReferenceBranchSelection.ReferenceBranchSelection.
Module Legacy:=RFPhaseMixedMAllCAddiwTrace.RFPhaseMixedMAllCAddiwTrace.
Definition structural_rows:seq B.mask_row := [::B.row_32868;B.row_32843;B.row_32818;B.row_32768;B.row_32793;B.row_32743;B.row_30269;B.row_30795;B.row_30547;B.row_30298;B.row_28098].
Definition cases(store:Store.t):Prop:=(exists n,n<6 /\is_zero(Store.acc(Branch.guard n)store)=false) \/
 FenceInstruction.FenceInstruction.ordinary_fence_pattern(Store.acc 14936%num store) \/
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num store).
Theorem actual_cases {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)row:
 List.In row structural_rows ->is_zero(Store.acc(B.class_id row)(A.lane_store view))=false ->cases(A.lane_store view).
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
   have Pattern:=M.selected_pattern B.row_30269 view ltac:(unfold B.all_rows;do 80 right;left;reflexivity)Active.
   right;left. exists 0. split;first reflexivity. exact Pattern.
 - subst row.
   have Pattern:=M.selected_pattern B.row_30795 view ltac:(unfold B.all_rows;do 85 right;left;reflexivity)Active.
   right;right. exists 0. split;first reflexivity. exact Pattern.
 - subst row.
   have Pattern:=M.selected_pattern B.row_30547 view ltac:(unfold B.all_rows;do 84 right;left;reflexivity)Active.
   right;right. exists 1. split;first reflexivity. exact Pattern.
 - subst row.
   have Pattern:=M.selected_pattern B.row_30298 view ltac:(unfold B.all_rows;do 83 right;left;reflexivity)Active.
   right;right. exists 2. split;first reflexivity. exact Pattern.
 - subst row.
   have Pattern:=M.selected_pattern B.row_28098 view ltac:(unfold B.all_rows;do 62 right;left;reflexivity)Active.
   right;right. exists 3. split;first reflexivity. exact Pattern.
Qed.
Theorem branches_allowed k before after n:n<6 ->is_zero(Store.acc(Branch.guard n)after)=false ->Legacy.allowed k before after.
Proof. move=>Bound Active. do 12 left. right. exists n. exact(conj Bound Active). Qed.
Theorem fence_allowed k before after:FenceInstruction.FenceInstruction.ordinary_fence_pattern(Store.acc 14936%num after) ->Legacy.allowed k before after.
Proof. move=>Pattern. do 2 left. right. exact Pattern. Qed.
Print Assumptions actual_cases.
End IMSelectedStructuralGPRCases.
