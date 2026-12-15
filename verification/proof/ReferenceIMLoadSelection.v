From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceBitwiseGuardExclusion ReferenceMemoryInstructionView ReferenceMemoryLBGuardExclusion ReferenceMemoryLHGuardExclusion ReferenceMemoryLWGuardExclusion ReferenceMemoryLDGuardExclusion ReferenceMemoryLBUGuardExclusion ReferenceMemoryLHUGuardExclusion ReferenceMemoryLWUGuardExclusion.
Module ReferenceIMLoadSelection.




Definition rows:seq NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_row:=[::NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32400;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32041;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31682;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28347;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31377;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31021;NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28704].
Definition row n:=nth NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28347 rows n.
Definition guard n:=NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id(row n).
Definition success n:VarOrder.T:=nth 28449%num[::32486%num;32143%num;31784%num;28449%num;31377%num;31123%num;28806%num]n.
Lemma member n:n<7 ->List.In(row n)NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Proof. destruct n as[|[|[|[|[|[|[|n]]]]]]];move=>Bound;try discriminate Bound.
 - unfold row,rows;cbn[nth];unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 90 right;left;reflexivity.
 - unfold row,rows;cbn[nth];unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 89 right;left;reflexivity.
 - unfold row,rows;cbn[nth];unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 88 right;left;reflexivity.
 - unfold row,rows;cbn[nth];unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 63 right;left;reflexivity.
 - unfold row,rows;cbn[nth];unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 87 right;left;reflexivity.
 - unfold row,rows;cbn[nth];unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 86 right;left;reflexivity.
 - unfold row,rows;cbn[nth];unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 64 right;left;reflexivity.
Qed.
Theorem active_fields {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)n:
 n<7 ->is_zero(Store.acc(guard n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\is_zero(Store.acc 41233%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 32(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Bound Selected.
 have Act:is_zero(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id(row n))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { destruct n as[|[|[|[|[|[|[|n]]]]]]];try discriminate Bound;exact Selected. }
 have Pattern:=NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern(row n)view(member n Bound)Act.
 have Shape:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view.
 case Valid:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Shape.
 - rewrite Shape in Pattern. destruct n as[|[|[|[|[|[|[|n]]]]]]];try discriminate Bound;vm_compute in Pattern;discriminate Pattern.
 - case Original:(is_zero(Store.acc 41233%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Shape.
   + rewrite Shape in Pattern. destruct n as[|[|[|[|[|[|[|n]]]]]]];try discriminate Bound;vm_compute in Pattern;discriminate Pattern.
   + exact(conj Valid(conj Original Shape)).
Qed.
Theorem excludes {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)n:
 n<7 ->is_zero(Store.acc(guard n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->forall id,List.In id NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets ->id!=guard n ->Store.acc id(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 destruct n as[|[|[|[|[|[|[|n]]]]]]];move=>Bound Selected id Member Different;try discriminate Bound.
 - exact(ReferenceMemoryLBGuardExclusion.ReferenceMemoryLBGuardExclusion.family_excludes view Selected id Member Different).
 - exact(ReferenceMemoryLHGuardExclusion.ReferenceMemoryLHGuardExclusion.family_excludes view Selected id Member Different).
 - exact(ReferenceMemoryLWGuardExclusion.ReferenceMemoryLWGuardExclusion.family_excludes view Selected id Member Different).
 - exact(ReferenceMemoryLDGuardExclusion.ReferenceMemoryLDGuardExclusion.family_excludes view Selected id Member Different).
 - exact(ReferenceMemoryLBUGuardExclusion.ReferenceMemoryLBUGuardExclusion.family_excludes view Selected id Member Different).
 - exact(ReferenceMemoryLHUGuardExclusion.ReferenceMemoryLHUGuardExclusion.family_excludes view Selected id Member Different).
 - exact(ReferenceMemoryLWUGuardExclusion.ReferenceMemoryLWUGuardExclusion.family_excludes view Selected id Member Different).
Qed.
End ReferenceIMLoadSelection.
