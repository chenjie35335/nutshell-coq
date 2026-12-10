From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import TypeFlowCertificates.
From NutProof Require ReferenceNarrowLoadOperandSum ReferenceNarrowLoadDataShape DUTLoadFormatGuards ReferenceMemoryLBGuardExclusion ReferenceMemoryLHGuardExclusion ReferenceMemoryLWGuardExclusion ReferenceMemoryLBUGuardExclusion ReferenceMemoryLHUGuardExclusion ReferenceMemoryLWUGuardExclusion ReferenceMemoryLDGuardExclusion ReferenceRFEffectSemantics ReferenceRFBitwiseBindings ReferenceRFActiveEffectBindings.
From NutProof Require Import ActualRegisterLane.
Module ReferenceNarrowRowEffect.
Module G:=ReferenceMemoryLDGuardExclusion.ReferenceMemoryLDGuardExclusion.
Import ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
Module K:=DUTLoadFormatGuards.DUTLoadFormatGuards.
Module NS:=ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.
Module S:=ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.
Definition selected_index(k:K.kind):nat:=match k with K.SignedByte=>64|K.SignedHalf=>63|K.SignedWord=>62|K.UnsignedByte=>61|K.UnsignedHalf=>60|K.UnsignedWord=>44 end.
Definition flags(k:K.kind):seq VarOrder.T:=match k with
|K.SignedByte=>[::32400%num;32486%num]
|K.SignedHalf=>[::32041%num;32143%num]
|K.SignedWord=>[::31682%num;31784%num]
|K.UnsignedByte=>[::31377%num]
|K.UnsignedHalf=>[::31021%num;31123%num]
|K.UnsignedWord=>[::28704%num;28806%num]
end.
Definition selected_row k:=WriteRow(flags k)(Some 15936%num)0(S.leaf k).
Definition before k:=take(selected_index k)ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows.
Definition after k:=drop(selected_index k).+1 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows.
Definition ready(k:K.kind)store:bool:=match k with
|K.SignedByte=>~~is_zero(Store.acc 32486%num store)
|K.SignedHalf=>~~is_zero(Store.acc 32143%num store)
|K.SignedWord=>~~is_zero(Store.acc 31784%num store)
|K.UnsignedByte=>true
|K.UnsignedHalf=>~~is_zero(Store.acc 31123%num store)
|K.UnsignedWord=>~~is_zero(Store.acc 28806%num store)
end.
Lemma rows_split k:ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows=before k++selected_row k::after k.
Proof. destruct k;vm_compute;reflexivity. Qed.
Definition excluded_row k r:=(0<size(row_flags r))&&(head 0%num(row_flags r)\in G.targets)&&(head 0%num(row_flags r)!=NS.guard k).
Lemma excluded_rows k:all(excluded_row k)(before k++after k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma family_excludes k {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc(NS.guard k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 forall id,List.In id G.targets ->id!=NS.guard k ->Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof. destruct k;move=>Active id Member Different.
 - exact(ReferenceMemoryLBGuardExclusion.ReferenceMemoryLBGuardExclusion.family_excludes view Active id Member Different).
 - exact(ReferenceMemoryLHGuardExclusion.ReferenceMemoryLHGuardExclusion.family_excludes view Active id Member Different).
 - exact(ReferenceMemoryLWGuardExclusion.ReferenceMemoryLWGuardExclusion.family_excludes view Active id Member Different).
 - exact(ReferenceMemoryLBUGuardExclusion.ReferenceMemoryLBUGuardExclusion.family_excludes view Active id Member Different).
 - exact(ReferenceMemoryLHUGuardExclusion.ReferenceMemoryLHUGuardExclusion.family_excludes view Active id Member Different).
 - exact(ReferenceMemoryLWUGuardExclusion.ReferenceMemoryLWUGuardExclusion.family_excludes view Active id Member Different).
Qed.
Lemma bool_member (T:eqType)(x:T)xs : x \in xs -> List.In x xs.
Proof.
 elim:xs=>[|y ys IH];first by rewrite in_nil.
 rewrite in_cons. move/orP=>[/eqP Equal|Member];[subst x;left;reflexivity|right;exact(IH Member)].
Qed.
Lemma row_inactive k config r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc(NS.guard k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 excluded_row k r=true ->row_active config(ActualRegisterLane.ActualRegisterLane.lane_store view)r=false.
Proof.
 move=>Active. unfold excluded_row. move/andP=>[/andP[Nonempty Member]Different].
 have Off:=family_excludes k view Active _ (bool_member _ _ _ Member)Different.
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
Lemma selected_active k config store:
 row_active config store(selected_row k)= ((~~is_zero(Store.acc(NS.guard k)store)) && (ready k store)) &&(lane_index config==to_nat(Store.acc 15936%num store)).
Proof. destruct k;by rewrite /row_active /selected_row /flags /ready /= !andbT. Qed.
Theorem actual_row_effect k config old {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc(NS.guard k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 apply_rows config(ActualRegisterLane.ActualRegisterLane.lane_store view)old ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows=
 if ((ready k(ActualRegisterLane.ActualRegisterLane.lane_store view)) && (lane_index config==to_nat(Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))
 then low 64(Store.acc(S.leaf k)(ActualRegisterLane.ActualRegisterLane.lane_store view))else low 64 old.
Proof.
 move=>Active.
 have Off:List.Forall(fun r=>row_active config(ActualRegisterLane.ActualRegisterLane.lane_store view)r=false)(before k++after k).
 { apply List.Forall_forall. move=>r Member. exact(row_inactive k config r view Active(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (excluded_rows k)Member)). }
 apply List.Forall_app in Off as[Before After].
 rewrite(rows_split k)(apply_inactive _ _ _ _ _ Before).
 change((if row_active config(ActualRegisterLane.ActualRegisterLane.lane_store view)(selected_row k)
 then low 64(Store.acc(S.leaf k)(ActualRegisterLane.ActualRegisterLane.lane_store view))
 else apply_rows config(ActualRegisterLane.ActualRegisterLane.lane_store view)old(after k))=
 if ((ready k(ActualRegisterLane.ActualRegisterLane.lane_store view)) && (lane_index config==to_nat(Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))
 then low 64(Store.acc(S.leaf k)(ActualRegisterLane.ActualRegisterLane.lane_store view))else low 64 old).
 rewrite(selected_active k config _)Active /=.
 case Match:((ready k(ActualRegisterLane.ActualRegisterLane.lane_store view)) && (lane_index config==to_nat(Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))) ;first reflexivity.
 have Keep:=apply_inactive config(ActualRegisterLane.ActualRegisterLane.lane_store view)old(after k)[::]After.
 rewrite cats0 in Keep. exact Keep.
Qed.
End ReferenceNarrowRowEffect.
