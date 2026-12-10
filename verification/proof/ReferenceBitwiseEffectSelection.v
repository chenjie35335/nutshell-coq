From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import TypeFlowCertificates.
From NutProof Require ReferenceBitwiseGuardExclusion ReferenceRFEffectSemantics ReferenceRFBitwiseBindings ReferenceRFActiveEffectBindings.
Module ReferenceBitwiseEffectSelection.
Import ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
Import ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.
Definition selected_index f:=match f with F0=>71|F1=>72|F2=>73|F3=>82|F4=>83|F5=>84|_=>0 end.
Definition selected_data f : VarOrder.T:=match f with F0=>(33514%num)|F1=>(33591%num)|F2=>(33668%num)|F3=>(34345%num)|F4=>(34419%num)|F5=>(34493%num)|_=>(0%num) end.

Definition selected_row f:=WriteRow[::ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f](Some(15936%num))0(selected_data f).
Definition before f:=take(selected_index f)ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows.
Definition after f:=drop(selected_index f).+1 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows.
Lemma rows_split f : ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.ordinary f=true ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows=before f++selected_row f::after f.
Proof. destruct f;vm_compute;intro H;try discriminate H;reflexivity. Qed.
Definition excluded_row f r:= (0<size(row_flags r)) &&
 (head(0%num)(row_flags r) \in ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets) &&
 (head(0%num)(row_flags r) != ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f).
Lemma excluded_rows f : ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.ordinary f=true ->
 all(excluded_row f)(before f++after f)=true.
Proof. destruct f;vm_compute;intro H;try discriminate H;reflexivity. Qed.
Lemma bool_member (T:eqType)(x:T)xs : x \in xs -> List.In x xs.
Proof.
 elim:xs=>[|y ys IH];first by rewrite in_nil.
 rewrite in_cons. move/orP=>[/eqP Equal|Member];[subst x;left;reflexivity|right;exact(IH Member)].
Qed.
Lemma row_inactive f config r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.ordinary f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 excluded_row f r=true -> row_active config(ActualRegisterLane.ActualRegisterLane.lane_store view)r=false.
Proof.
 intros Ordinary Active. unfold excluded_row. move/andP=>[/andP[Nonempty Member]Different].
 have Off:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.family_excludes f view Ordinary Active _ (bool_member _ _ _ Member)Different.
 unfold row_active. destruct(row_flags r)as[|g rest]eqn:Flags;first discriminate Nonempty.
 cbn[head]in Off. cbn[all]. rewrite Off. reflexivity.
Qed.
Lemma apply_inactive config store old prefix suffix :
 List.Forall(fun r=>row_active config store r=false)prefix ->
 apply_rows config store old(prefix++suffix)=apply_rows config store old suffix.
Proof.
 intro Off. induction Off as[|r rest Zero Rest IH];first reflexivity.
 cbn[cat apply_rows]. rewrite Zero. exact IH.
Qed.
Theorem actual_row_effect f config old {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.ordinary f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 apply_rows config(ActualRegisterLane.ActualRegisterLane.lane_store view)old ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows=
 if lane_index config == to_nat(Store.acc(15936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))
 then low 64(Store.acc(selected_data f)(ActualRegisterLane.ActualRegisterLane.lane_store view))else low 64 old.
Proof.
 intros Ordinary Active.
 have Off:List.Forall(fun r=>row_active config(ActualRegisterLane.ActualRegisterLane.lane_store view)r=false)(before f++after f).
 { apply List.Forall_forall. intros r Member. exact(row_inactive f config r view Ordinary Active(TFN.all_list_member _ _ _ _ (excluded_rows f Ordinary)Member)). }
 apply List.Forall_app in Off as[Before After].
 rewrite(rows_split f Ordinary)(apply_inactive _ _ _ _ _ Before).
 change ((if (~~is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))) && true && (lane_index config==to_nat(Store.acc(15936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))) then low 64(Store.acc(selected_data f)(ActualRegisterLane.ActualRegisterLane.lane_store view)) else apply_rows config(ActualRegisterLane.ActualRegisterLane.lane_store view)old(after f)) = if lane_index config==to_nat(Store.acc(15936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)) then low 64(Store.acc(selected_data f)(ActualRegisterLane.ActualRegisterLane.lane_store view))else low 64 old).
 rewrite Active. cbn[negb andb].
 case Match:(lane_index config==to_nat(Store.acc(15936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 have Keep:=apply_inactive config(ActualRegisterLane.ActualRegisterLane.lane_store view)old(after f)[::]After.
 rewrite cats0 in Keep. exact Keep.
Qed.
Print Assumptions actual_row_effect.
End ReferenceBitwiseEffectSelection.
