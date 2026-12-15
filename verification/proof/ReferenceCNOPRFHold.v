From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceCNOPGuardExclusion ReferenceRFEffectSemantics ReferenceRFActiveEffectBindings ReferenceRFActiveEffect.
Module ReferenceCNOPRFHold.
Import ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
Definition excluded_row r:=(0<size(row_flags r)) &&
 (head 0%num(row_flags r) \in ReferenceCNOPGuardExclusion.ReferenceCNOPGuardExclusion.targets) &&
 (head 0%num(row_flags r)!=25087%num).
Lemma excluded_rows:all excluded_row ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma boolean_member (T:eqType)(x:T)xs:x \in xs ->List.In x xs.
Proof.
 elim:xs=>[|y ys IH];first by rewrite in_nil.
 rewrite in_cons. move/orP=>[/eqP Same|Member];[subst x;left;reflexivity|right;exact(IH Member)].
Qed.
Theorem actual_rows_inactive {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 25087%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 forall config,List.Forall(fun r=>row_active config(ActualRegisterLane.ActualRegisterLane.lane_store view)r=false)ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows.
Proof.
 move=>Active config. apply List.Forall_forall. move=>r Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ excluded_rows Member.
 unfold excluded_row in Check. move/andP:Check=>[/andP[Nonempty Target]Different].
 have Off:=ReferenceCNOPGuardExclusion.ReferenceCNOPGuardExclusion.family_excludes view Active _ (boolean_member _ _ _ Target)Different.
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
Theorem actual_row_effect {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)config old:
 is_zero(Store.acc 25087%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 apply_rows config(ActualRegisterLane.ActualRegisterLane.lane_store view)old ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows=low 64 old.
Proof. move=>Active. exact(inactive_rows_hold _ _ _ _(actual_rows_inactive view Active config)). Qed.
End ReferenceCNOPRFHold.
