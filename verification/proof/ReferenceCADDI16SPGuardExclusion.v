From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceCADDI4SPNGuardExclusion ReferenceCBasicImmediateGuardExclusion CRegisterAddReferenceExclusion DecoderMaskDisjoint.
Module ReferenceCADDI16SPGuardExclusion.


Definition targets:=ReferenceCADDI4SPNGuardExclusion.ReferenceCADDI4SPNGuardExclusion.targets.
Lemma selected_member:List.In ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26351 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Proof. unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 49 right;left;reflexivity. Qed.
Lemma disjoint_table:all(fun r=>(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r==26351%num)||(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r==26510%num)||
 (andB(ReferenceCADDI4SPNGuardExclusion.ReferenceCADDI4SPNGuardExclusion.literal32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26351)(ReferenceCADDI4SPNGuardExclusion.ReferenceCADDI4SPNGuardExclusion.mask32 r)!=andB(ReferenceCADDI4SPNGuardExclusion.ReferenceCADDI4SPNGuardExclusion.literal32 r)(ReferenceCADDI4SPNGuardExclusion.ReferenceCADDI4SPNGuardExclusion.mask32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26351)))ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows=true.
Proof. vm_compute;reflexivity. Qed.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma excludes_row r:List.In r ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows ->ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r!=26351%num ->
 is_zero(Store.acc 26351%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Member Different Active.
 case Other:(is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 have Cert:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ disjoint_table Member.
 have NotSame:=negbTE Different. rewrite NotSame /= in Cert.
 case Lui:(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r==26510%num)in Cert.
 - move/eqP:Lui=>Same.
   have LActive:is_zero(Store.acc 26510%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite -Same.
   have Off:=ReferenceCBasicImmediateGuardExclusion.ReferenceCBasicImmediateGuardExclusion.family_excludes view CBasicImmediateSelection.CBasicImmediateSelection.CLUI LActive 26351%num ltac:(apply LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in;vm_compute;reflexivity)Logic.eq_refl.
   rewrite Off in Active. discriminate Active.
 - change((andB(ReferenceCADDI4SPNGuardExclusion.ReferenceCADDI4SPNGuardExclusion.literal32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26351)(ReferenceCADDI4SPNGuardExclusion.ReferenceCADDI4SPNGuardExclusion.mask32 r)!=andB(ReferenceCADDI4SPNGuardExclusion.ReferenceCADDI4SPNGuardExclusion.literal32 r)(ReferenceCADDI4SPNGuardExclusion.ReferenceCADDI4SPNGuardExclusion.mask32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26351))=true)in Cert.
   have One:=ReferenceCADDI4SPNGuardExclusion.ReferenceCADDI4SPNGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26351 view selected_member(CRegisterAddReferenceExclusion.CRegisterAddReferenceExclusion.compare_active view ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26351 selected_member Active).
   have Two:=ReferenceCADDI4SPNGuardExclusion.ReferenceCADDI4SPNGuardExclusion.selected_pattern r view Member(CRegisterAddReferenceExclusion.CRegisterAddReferenceExclusion.compare_active view r Member Other).
   have[W1 _]:=proj1(List.Forall_forall _ _)ReferenceCADDI4SPNGuardExclusion.ReferenceCADDI4SPNGuardExclusion.padded ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26351 selected_member.
   have[W2 _]:=proj1(List.Forall_forall _ _)ReferenceCADDI4SPNGuardExclusion.ReferenceCADDI4SPNGuardExclusion.padded r Member.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceCADDI4SPNGuardExclusion.ReferenceCADDI4SPNGuardExclusion.mask32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26351)(ReferenceCADDI4SPNGuardExclusion.ReferenceCADDI4SPNGuardExclusion.mask32 r)(size_low _ _)W1 W2.
   rewrite One Two in Cross. rewrite Cross eqxx in Cert. discriminate Cert.
Qed.
Theorem family_excludes:
 is_zero(Store.acc 26351%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 forall id,List.In id targets ->id!=26351%num ->is_zero(Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Active id Member Different. apply List.in_app_or in Member as[Member|[Same|Empty]];last contradiction.
 - apply List.in_map_iff in Member as[r[Same Row]]. subst id. exact(excludes_row r Row Different Active).
 - subst id. by rewrite(ReferenceCADDI4SPNGuardExclusion.ReferenceCADDI4SPNGuardExclusion.disabled_false view).
Qed.
End Actual.
End ReferenceCADDI16SPGuardExclusion.
