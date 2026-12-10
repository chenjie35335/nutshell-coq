From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceCAddiwSelection ReferenceCAddiwGuardExclusion ReferenceRFStandardSources ReferenceBitwiseDestination ReferenceBitwiseImmediateI ReferenceRFStandardSourceLeaves ReferenceRFIndexedRead.
Module ReferenceCAddiwSourceFields.
Module F:=ReferenceCAddiwSelection.ReferenceCAddiwSelection.
Module X:=ReferenceCAddiwGuardExclusion.ReferenceCAddiwGuardExclusion.
Module G:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.
Module S:=ReferenceRFStandardSources.ReferenceRFStandardSources.
Module D:=ReferenceBitwiseDestination.ReferenceBitwiseDestination.
Module I:=ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module TFN:=LoFormalNodeEquations.LoFormalNodeEquations.
Definition selected_leaf:=40232%num.
Lemma source_selected_rows:all(fun r=>(S.control r!=23817%num)||(S.leaf r==selected_leaf))S.rows0=true.
Proof. vm_compute;reflexivity. Qed.
Lemma source_selected_member:23817%num \in map S.control S.rows0=true.
Proof. vm_compute;reflexivity. Qed.
Lemma source_guards:all(fun r=>S.control r \in G.targets)S.rows0=true.
Proof. vm_compute;reflexivity. Qed.
Lemma destination_selected_rows:all(fun r=>(S.control r!=23817%num)||(S.leaf r==21679%num))D.rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma destination_selected_member:23817%num \in map S.control D.rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma destination_guards:all(fun r=>S.control r \in G.targets)D.rows=true.
Proof. vm_compute;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma selected_leaf_value:Store.acc(selected_leaf)(L.lane_store view)=extract 11 7(Store.acc 14936%num(L.lane_store view)).
Proof. exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.leaf_40232 view). Qed.

Lemma source_tree:is_zero(Store.acc(23817%num)(L.lane_store view))=false ->
 Store.acc 40182%num(L.lane_store view)=extract 11 7(Store.acc 14936%num(L.lane_store view)).
Proof.
 move=>Active.
 have Ready:List.Forall(S.ready(L.lane_store view))S.rows0.
 { apply List.Forall_forall. move=>r Member. exact(S.row_value view false r Member). }
 have Tree:=S.tree_evaluate _ _ Ready(S.connected_rows false).
 change(Store.acc 40182%num(L.lane_store view)=S.evaluate(L.lane_store view)S.rows0)in Tree.
 rewrite Tree. apply S.evaluate_selected;first exact(size_extract _ _ _).
 - apply List.Forall_forall. move=>r Member On.
   case Same:(S.control r==23817%num).
   + have Leaf:=TFN.all_list_member _ _ _ _ (source_selected_rows)Member.
     rewrite Same /= in Leaf. move/eqP:Leaf=>Leaf. rewrite Leaf. exact(selected_leaf_value).
   + have MemberG:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (TFN.all_list_member _ _ _ _ source_guards Member).
     have Off:=X.family_excludes tt view Logic.eq_refl Active _ MemberG ltac:(by rewrite Same).
     rewrite Off in On. discriminate On.
 - have Member:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (source_selected_member).
   apply List.in_map_iff in Member as[r[Same Member]]. exists r. split;first exact Member. by rewrite Same.
Qed.
Theorem actual_source_index:is_zero(Store.acc(23817%num)(L.lane_store view))=false ->
 Store.acc 21679%num(L.lane_store view)=extract 11 7(Store.acc 9773%num(L.lane_store view)).
Proof.
 move=>Active. have[Valid Decode]:=F.active_instruction view Active.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(190,47)21679%num 40181%num 5 Logic.eq_refl Logic.eq_refl(S.source_type view false 40181%num(or_intror(or_introl Logic.eq_refl))))(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(190,46)40181%num 40182%num 5 Logic.eq_refl Logic.eq_refl(S.source_type view false 40182%num(or_introl Logic.eq_refl))Valid)(source_tree Active)Decode.
 by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _).
Qed.
Lemma destination_tree:is_zero(Store.acc(23817%num)(L.lane_store view))=false ->
 Store.acc 34688%num(L.lane_store view)=extract 11 7(Store.acc 9773%num(L.lane_store view)).
Proof.
 move=>Active.
 have Ready:List.Forall(S.ready(L.lane_store view))D.rows.
 { apply List.Forall_forall. move=>r Member. exact(D.row_value view r Member). }
 have Tree:=S.tree_evaluate _ _ Ready D.connected_rows.
 change(Store.acc 34688%num(L.lane_store view)=S.evaluate(L.lane_store view)D.rows)in Tree.
 rewrite Tree. apply S.evaluate_selected;first exact(size_extract _ _ _).
 - apply List.Forall_forall. move=>r Member On.
   case Same:(S.control r==23817%num).
   + have Leaf:=TFN.all_list_member _ _ _ _ (destination_selected_rows)Member.
     rewrite Same /= in Leaf. move/eqP:Leaf=>Leaf. rewrite Leaf. exact(actual_source_index Active).
   + have MemberG:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (TFN.all_list_member _ _ _ _ destination_guards Member).
     have Off:=X.family_excludes tt view Logic.eq_refl Active _ MemberG ltac:(by rewrite Same).
     rewrite Off in On. discriminate On.
 - have Member:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (destination_selected_member).
   apply List.in_map_iff in Member as[r[Same Member]]. exists r. split;first exact Member. by rewrite Same.
Qed.
Theorem actual_destination:is_zero(Store.acc(23817%num)(L.lane_store view))=false ->
 Store.acc 15936%num(L.lane_store view)=extract 11 7(Store.acc 9773%num(L.lane_store view)).
Proof.
 move=>Active. have[Valid _]:=F.active_instruction view Active.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(238,0)15936%num 34687%num 5 Logic.eq_refl Logic.eq_refl(D.source_type view 34687%num(or_intror(or_introl Logic.eq_refl))))(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(237,127)34687%num 34688%num 5 Logic.eq_refl Logic.eq_refl(D.source_type view 34688%num(or_introl Logic.eq_refl))Valid)(destination_tree Active).
 by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _).
Qed.
Definition left_port:=nth(I.ReadPort 0%num[::]0%num)I.ports 7.
Theorem actual_left_read:
 Store.acc 23898%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(I.bank_identifier(to_nat(Store.acc 15936%num(L.lane_store view))))(L.lane_store view)).
Proof. exact(ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read left_port view ltac:(unfold left_port,I.ports;do 7 right;left;reflexivity)). Qed.
End Actual.
Print Assumptions actual_destination.
End ReferenceCAddiwSourceFields.
