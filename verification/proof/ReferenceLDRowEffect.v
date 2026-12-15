From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import TypeFlowCertificates.
From NutProof Require ReferenceMemoryLDGuardExclusion ReferenceRFEffectSemantics ReferenceRFBitwiseBindings ReferenceRFActiveEffectBindings.
From NutProof Require Import ActualRegisterLane.
Module ReferenceLDRowEffect.

Import ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
Definition selected_index:=43.
Definition selected_row:=WriteRow[::28347%num;28449%num](Some 15936%num)0 28499%num.
Definition selected_data:=28499%num.
Definition before:=take selected_index ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows.
Definition after:=drop selected_index.+1 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows.
Lemma rows_split:
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows=before++selected_row::after.
Proof. unfold before,after,selected_index,selected_row. vm_compute;reflexivity. Qed.
Definition excluded_row r:= (0<size(row_flags r)) &&
 (head 0%num(row_flags r) \in NutProof.ReferenceMemoryLDGuardExclusion.ReferenceMemoryLDGuardExclusion.targets) &&
 (head 0%num(row_flags r) != 28347%num).
Lemma excluded_rows:all excluded_row(before++after)=true.
Proof. unfold before,after,selected_index,excluded_row. vm_compute;reflexivity. Qed.
Lemma bool_member (T:eqType)(x:T)xs : x \in xs -> List.In x xs.
Proof.
 elim:xs=>[|y ys IH];first by rewrite in_nil.
 rewrite in_cons. move/orP=>[/eqP Equal|Member];[subst x;left;reflexivity|right;exact(IH Member)].
Qed.
Lemma row_inactive config r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc(28347%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 excluded_row r=true ->row_active config(ActualRegisterLane.ActualRegisterLane.lane_store view)r=false.
Proof.
 move=>Active. unfold excluded_row. move/andP=>[/andP[Nonempty Member]Different].
 have Off:=NutProof.ReferenceMemoryLDGuardExclusion.ReferenceMemoryLDGuardExclusion.family_excludes view Active _ (bool_member _ _ _ Member)Different.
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
Lemma selected_active config store:
 row_active config store selected_row= ((~~is_zero(Store.acc 28347%num store)) && (~~is_zero(Store.acc 28449%num store))) &&(lane_index config==to_nat(Store.acc 15936%num store)).
Proof. by rewrite /row_active /selected_row /= andbT. Qed.
Theorem actual_row_effect config old {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc(28347%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 apply_rows config(ActualRegisterLane.ActualRegisterLane.lane_store view)old ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows=
 if ((~~is_zero(Store.acc 28449%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) && (lane_index config==to_nat(Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))
 then low 64(Store.acc(selected_data)(ActualRegisterLane.ActualRegisterLane.lane_store view))else low 64 old.
Proof.
 move=>Active.
 have Off:List.Forall(fun r=>row_active config(ActualRegisterLane.ActualRegisterLane.lane_store view)r=false)(before++after).
 { apply List.Forall_forall. move=>r Member. exact(row_inactive config r view Active(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ excluded_rows Member)). }
 apply List.Forall_app in Off as[Before After].
 rewrite rows_split(apply_inactive _ _ _ _ _ Before).
 change((if row_active config(ActualRegisterLane.ActualRegisterLane.lane_store view)(selected_row)
 then low 64(Store.acc(selected_data)(ActualRegisterLane.ActualRegisterLane.lane_store view))
 else apply_rows config(ActualRegisterLane.ActualRegisterLane.lane_store view)old(after))=
 if ((~~is_zero(Store.acc 28449%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) && (lane_index config==to_nat(Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))
 then low 64(Store.acc(selected_data)(ActualRegisterLane.ActualRegisterLane.lane_store view))else low 64 old).
 rewrite(selected_active config _)Active /=.
 case Match:((~~is_zero(Store.acc 28449%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) && (lane_index config==to_nat(Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))) ;first reflexivity.
 have Keep:=apply_inactive config(ActualRegisterLane.ActualRegisterLane.lane_store view)old(after)[::]After.
 rewrite cats0 in Keep. exact Keep.
Qed.
End ReferenceLDRowEffect.
