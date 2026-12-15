From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceCJGuardExclusion ReferenceCBGuardExclusion ReferenceCJRGuardExclusion IMCCControlCapture ReferenceBitwiseGuardExclusion ReferenceRFEffectSemantics ReferenceRFActiveEffectBindings ReferenceRFActiveEffect.
Module ReferenceCControlRFHold.
Import ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
Definition excluded_row op r:=(0<size(row_flags r)) &&
 (head 0%num(row_flags r) \in ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets) &&
 (head 0%num(row_flags r)!=IMCCControlCapture.IMCCControlCapture.guard op).
Lemma excluded_rows op:op<>CControlCaptureDecode.CControlCaptureDecode.O.CJALR ->all(excluded_row op)ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows=true.
Proof. destruct op;move=>NoLink;try(vm_compute;reflexivity). exfalso. exact(NoLink(erefl _)). Qed.
Lemma boolean_member (T:eqType)(x:T)xs:x \in xs ->List.In x xs.
Proof.
 elim:xs=>[|y ys IH];first by rewrite in_nil.
 rewrite in_cons. move/orP=>[/eqP Same|Member];[subst x;left;reflexivity|right;exact(IH Member)].
Qed.
Theorem actual_rows_inactive {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 op<>CControlCaptureDecode.CControlCaptureDecode.O.CJALR ->is_zero(Store.acc (IMCCControlCapture.IMCCControlCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 forall config,List.Forall(fun r=>row_active config(ActualRegisterLane.ActualRegisterLane.lane_store view)r=false)ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows.
Proof.
 move=>NoLink Active config. apply List.Forall_forall. move=>r Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (excluded_rows op NoLink) Member.
 unfold excluded_row in Check. move/andP:Check=>[/andP[Nonempty Target]Different].
 have Off:Store.acc(head 0%num(row_flags r))(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { have TargetMember:=boolean_member _ _ _ Target. destruct op.
 - exact(ReferenceCJGuardExclusion.ReferenceCJGuardExclusion.family_excludes tt view(erefl true)Active _ TargetMember Different).
 - exact(ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ view(erefl true)Active _ TargetMember Different).
 - exact(ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ view(erefl true)Active _ TargetMember Different).
 - exact(ReferenceCJRGuardExclusion.ReferenceCJRGuardExclusion.family_excludes tt view(erefl true)Active _ TargetMember Different).
 - exfalso. exact(NoLink(erefl _)). }
 unfold row_active.
 destruct(row_flags r)as[|flag flags]eqn:Flags;first discriminate Nonempty.
 cbn[head]in Off. cbn[all]. rewrite Off. reflexivity.
Qed.
Lemma inactive_rows_hold config store old rows:
 List.Forall(fun r=>row_active config store r=false)rows ->apply_rows config store old rows=low 64 old.
Proof.
 move=>Off. induction Off as[|r rows Zero Rest IH];first reflexivity.
 cbn[apply_rows]. by rewrite Zero.
Qed.
Theorem actual_row_effect {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op config old:
 op<>CControlCaptureDecode.CControlCaptureDecode.O.CJALR ->is_zero(Store.acc (IMCCControlCapture.IMCCControlCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 apply_rows config(ActualRegisterLane.ActualRegisterLane.lane_store view)old ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows=low 64 old.
Proof. move=>NoLink Active. exact(inactive_rows_hold _ _ _ _(actual_rows_inactive view op NoLink Active config)). Qed.
End ReferenceCControlRFHold.
