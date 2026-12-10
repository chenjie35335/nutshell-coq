From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import TypeFlowCertificates.
From NutProof Require ReferenceCSRGuardExclusion CSRRegisterSourceKindDecode ReferenceBitwiseGuardExclusion ReferenceRFEffectSemantics ReferenceRFBitwiseBindings ReferenceRFActiveEffectBindings.
Module ReferenceCSRRowEffect.
Import ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
Definition selected_index op:=match op with 1=>5|2=>4|3=>3|5=>2|6=>1|7=>0|_=>0 end.
Definition selected_row op:=match op with
 |1=>WriteRow[::19917%num;20013%num;20555%num](Some 15936%num)0 20587%num
 |2=>WriteRow[::18992%num;19110%num](Some 15936%num)0 19649%num
 |3=>WriteRow[::18066%num;18184%num](Some 15936%num)0 18723%num
 |5=>WriteRow[::17133%num;17251%num;17765%num](Some 15936%num)0 17797%num
 |6=>WriteRow[::16207%num;16325%num](Some 15936%num)0 16864%num
 |7=>WriteRow[::15276%num;15395%num](Some 15936%num)0 15935%num
 |_=>WriteRow[::](Some 15936%num)0 0%num end.
Definition selected_data op:=row_data(selected_row op).
Definition enabled op store:=all(fun id=> ~~is_zero(Store.acc id store))(row_flags(selected_row op)).
Definition before op:=take(selected_index op)ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows.
Definition after op:=drop(selected_index op).+1 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows.
Lemma rows_split op:List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows=before op++selected_row op::after op.
Proof.
 cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In].
 move=>[Same|[Same|[Same|[Same|[Same|[Same|False]]]]]];try contradiction;subst op;vm_compute;reflexivity.
Qed.
Definition excluded_row op r:= (0<size(row_flags r)) &&
 (head 0%num(row_flags r) \in ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets) &&
 (head 0%num(row_flags r) != ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.main_guard op).
Lemma excluded_rows op:List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 all(excluded_row op)(before op++after op)=true.
Proof.
 cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In].
 move=>[Same|[Same|[Same|[Same|[Same|[Same|False]]]]]];try contradiction;subst op;vm_compute;reflexivity.
Qed.
Lemma bool_member (T:eqType)(x:T)xs : x \in xs -> List.In x xs.
Proof.
 elim:xs=>[|y ys IH];first by rewrite in_nil.
 rewrite in_cons. move/orP=>[/eqP Equal|Member];[subst x;left;reflexivity|right;exact(IH Member)].
Qed.
Lemma row_inactive op config r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 excluded_row op r=true ->row_active config(ActualRegisterLane.ActualRegisterLane.lane_store view)r=false.
Proof.
 move=>Class Pattern. unfold excluded_row. move/andP=>[/andP[Nonempty Member]Different].
 have Off:=ReferenceCSRGuardExclusion.ReferenceCSRGuardExclusion.family_excludes op view Class Pattern _ (bool_member _ _ _ Member)Different.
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
Lemma selected_active op config store:List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 row_active config store(selected_row op)=enabled op store &&(lane_index config==to_nat(Store.acc 15936%num store)).
Proof.
 cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In].
 move=>[Same|[Same|[Same|[Same|[Same|[Same|False]]]]]];try contradiction;subst op;reflexivity.
Qed.
(* Permission and CSR read-enable flags remain in enabled; this theorem does
   not assert they are true merely from instruction opcode selection. *)
Theorem actual_row_effect op config old {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 apply_rows config(ActualRegisterLane.ActualRegisterLane.lane_store view)old ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows=
 if enabled op(ActualRegisterLane.ActualRegisterLane.lane_store view) &&(lane_index config==to_nat(Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))
 then low 64(Store.acc(selected_data op)(ActualRegisterLane.ActualRegisterLane.lane_store view))else low 64 old.
Proof.
 move=>Class Pattern.
 have Off:List.Forall(fun r=>row_active config(ActualRegisterLane.ActualRegisterLane.lane_store view)r=false)(before op++after op).
 { apply List.Forall_forall. move=>r Member. exact(row_inactive op config r view Class Pattern(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (excluded_rows op Class)Member)). }
 apply List.Forall_app in Off as[Before After].
 rewrite(rows_split op Class)(apply_inactive _ _ _ _ _ Before).
 change((if row_active config(ActualRegisterLane.ActualRegisterLane.lane_store view)(selected_row op)
 then low 64(Store.acc(selected_data op)(ActualRegisterLane.ActualRegisterLane.lane_store view))
 else apply_rows config(ActualRegisterLane.ActualRegisterLane.lane_store view)old(after op))=
 if enabled op(ActualRegisterLane.ActualRegisterLane.lane_store view) &&(lane_index config==to_nat(Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))
 then low 64(Store.acc(selected_data op)(ActualRegisterLane.ActualRegisterLane.lane_store view))else low 64 old).
 rewrite(selected_active op config _ Class).
 case Match:(enabled op(ActualRegisterLane.ActualRegisterLane.lane_store view) &&(lane_index config==to_nat(Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))));first reflexivity.
 have Keep:=apply_inactive config(ActualRegisterLane.ActualRegisterLane.lane_store view)old(after op)[::]After.
 rewrite cats0 in Keep. exact Keep.
Qed.
Print Assumptions actual_row_effect.
End ReferenceCSRRowEffect.
