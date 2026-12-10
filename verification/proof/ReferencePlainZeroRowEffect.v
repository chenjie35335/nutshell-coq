From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require PlainCompressedGuards ReferencePlainZeroDestination ReferenceBitwiseGuardExclusion ReferenceRFActiveEffect.
Module ReferencePlainZeroRowEffect.
Import ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
Definition classification r:=match row_destination r with Some id=>id==15936%num|None=>false end ||
 ((0<size(row_flags r))&&((head 0%num(row_flags r) \in map ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id PlainCompressedGuards.PlainCompressedGuards.compressed_rows)||(head 0%num(row_flags r)==26816%num))).
Lemma classified:all classification ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows=true.
Proof. vm_compute. reflexivity. Qed.
Theorem row_off config {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)r:
 List.In r ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows ->
 low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5 ->
 (lane_index config==0)=false ->row_active config(ActualRegisterLane.ActualRegisterLane.lane_store view)r=false.
Proof.
 move=>Member Low Zero Nonzero.
 have Class:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ classified Member.
 unfold classification in Class. move/orP:Class=>[Standard|/andP[Nonempty /orP[Compressed|Disabled]]].
 - destruct(row_destination r)as[id|]eqn:Dest;last discriminate Standard.
   move/eqP:Standard=>Same. subst id. unfold row_active. rewrite Dest(ReferencePlainZeroDestination.ReferencePlainZeroDestination.actual_zero view Low Zero).
   change(all(fun id=> ~~is_zero(Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)))(row_flags r) &&(lane_index config==0)=false). by rewrite Nonzero andbF.
 - have CM:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Compressed.
   apply List.in_map_iff in CM as[row[Same CM]].
   have Off:=PlainCompressedGuards.PlainCompressedGuards.compressed_guard_false row view CM Low.
   rewrite Same in Off. unfold row_active. destruct(row_flags r)as[|g rest]eqn:Flags;first discriminate Nonempty.
   cbn[head]in Off. cbn[all]. by rewrite Off.
 - move/eqP:Disabled=>Same.
   have Off:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.disabled_false view.
   rewrite -Same in Off. unfold row_active. destruct(row_flags r)as[|g rest]eqn:Flags;first discriminate Nonempty.
   cbn[head]in Off. cbn[all]. by rewrite Off.
Qed.
Theorem rows_hold config old {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5 ->
 (lane_index config==0)=false ->
 apply_rows config(ActualRegisterLane.ActualRegisterLane.lane_store view)old ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows=low 64 old.
Proof.
 move=>Low Zero Nonzero.
 have Off:List.Forall(fun r=>row_active config(ActualRegisterLane.ActualRegisterLane.lane_store view)r=false)ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows.
 { apply List.Forall_forall. move=>r Member. exact(row_off config view r Member Low Zero Nonzero). }
 induction Off;first reflexivity. cbn[apply_rows]. by rewrite H IHOff.
Qed.
Print Assumptions rows_hold.
End ReferencePlainZeroRowEffect.
