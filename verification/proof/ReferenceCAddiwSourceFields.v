From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceCAddiwSelection ReferenceCAddiwGuardExclusion ReferenceRFStandardSources ReferenceBitwiseDestination ReferenceBitwiseImmediateI ReferenceRFStandardSourceLeaves ReferenceRFIndexedRead.
Module ReferenceCAddiwSourceFields.









Definition selected_leaf:=40232%num.
Lemma source_selected_rows:all(fun r=>(ReferenceRFStandardSources.ReferenceRFStandardSources.control r!=23817%num)||(ReferenceRFStandardSources.ReferenceRFStandardSources.leaf r==selected_leaf))ReferenceRFStandardSources.ReferenceRFStandardSources.rows0=true.
Proof. vm_compute;reflexivity. Qed.
Lemma source_selected_member:23817%num \in map ReferenceRFStandardSources.ReferenceRFStandardSources.control ReferenceRFStandardSources.ReferenceRFStandardSources.rows0=true.
Proof. vm_compute;reflexivity. Qed.
Lemma source_guards:all(fun r=>ReferenceRFStandardSources.ReferenceRFStandardSources.control r \in ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.targets)ReferenceRFStandardSources.ReferenceRFStandardSources.rows0=true.
Proof. vm_compute;reflexivity. Qed.
Lemma destination_selected_rows:all(fun r=>(ReferenceRFStandardSources.ReferenceRFStandardSources.control r!=23817%num)||(ReferenceRFStandardSources.ReferenceRFStandardSources.leaf r==21679%num))ReferenceBitwiseDestination.ReferenceBitwiseDestination.rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma destination_selected_member:23817%num \in map ReferenceRFStandardSources.ReferenceRFStandardSources.control ReferenceBitwiseDestination.ReferenceBitwiseDestination.rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma destination_guards:all(fun r=>ReferenceRFStandardSources.ReferenceRFStandardSources.control r \in ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.targets)ReferenceBitwiseDestination.ReferenceBitwiseDestination.rows=true.
Proof. vm_compute;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma selected_leaf_value:Store.acc(selected_leaf)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.leaf_40232 view). Qed.

Lemma source_tree:is_zero(Store.acc(23817%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 40182%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have Ready:List.Forall(ReferenceRFStandardSources.ReferenceRFStandardSources.ready(ActualRegisterLane.ActualRegisterLane.lane_store view))ReferenceRFStandardSources.ReferenceRFStandardSources.rows0.
 { apply List.Forall_forall. move=>r Member. exact(ReferenceRFStandardSources.ReferenceRFStandardSources.row_value view false r Member). }
 have Tree:=ReferenceRFStandardSources.ReferenceRFStandardSources.tree_evaluate _ _ Ready(ReferenceRFStandardSources.ReferenceRFStandardSources.connected_rows false).
 change(Store.acc 40182%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=ReferenceRFStandardSources.ReferenceRFStandardSources.evaluate(ActualRegisterLane.ActualRegisterLane.lane_store view)ReferenceRFStandardSources.ReferenceRFStandardSources.rows0)in Tree.
 rewrite Tree. apply ReferenceRFStandardSources.ReferenceRFStandardSources.evaluate_selected;first exact(size_extract _ _ _).
 - apply List.Forall_forall. move=>r Member On.
   case Same:(ReferenceRFStandardSources.ReferenceRFStandardSources.control r==23817%num).
   + have Leaf:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (source_selected_rows)Member.
     rewrite Same /= in Leaf. move/eqP:Leaf=>Leaf. rewrite Leaf. exact(selected_leaf_value).
   + have MemberG:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ source_guards Member).
     have Off:=ReferenceCAddiwGuardExclusion.ReferenceCAddiwGuardExclusion.family_excludes tt view Logic.eq_refl Active _ MemberG ltac:(by rewrite Same).
     rewrite Off in On. discriminate On.
 - have Member:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (source_selected_member).
   apply List.in_map_iff in Member as[r[Same Member]]. exists r. split;first exact Member. by rewrite Same.
Qed.
Theorem actual_source_index:is_zero(Store.acc(23817%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 21679%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. have[Valid Decode]:=ReferenceCAddiwSelection.ReferenceCAddiwSelection.active_instruction view Active.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(190,47)21679%num 40181%num 5 Logic.eq_refl Logic.eq_refl(ReferenceRFStandardSources.ReferenceRFStandardSources.source_type view false 40181%num(or_intror(or_introl Logic.eq_refl))))(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(190,46)40181%num 40182%num 5 Logic.eq_refl Logic.eq_refl(ReferenceRFStandardSources.ReferenceRFStandardSources.source_type view false 40182%num(or_introl Logic.eq_refl))Valid)(source_tree Active)Decode.
 by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _).
Qed.
Lemma destination_tree:is_zero(Store.acc(23817%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 34688%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have Ready:List.Forall(ReferenceRFStandardSources.ReferenceRFStandardSources.ready(ActualRegisterLane.ActualRegisterLane.lane_store view))ReferenceBitwiseDestination.ReferenceBitwiseDestination.rows.
 { apply List.Forall_forall. move=>r Member. exact(ReferenceBitwiseDestination.ReferenceBitwiseDestination.row_value view r Member). }
 have Tree:=ReferenceRFStandardSources.ReferenceRFStandardSources.tree_evaluate _ _ Ready ReferenceBitwiseDestination.ReferenceBitwiseDestination.connected_rows.
 change(Store.acc 34688%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=ReferenceRFStandardSources.ReferenceRFStandardSources.evaluate(ActualRegisterLane.ActualRegisterLane.lane_store view)ReferenceBitwiseDestination.ReferenceBitwiseDestination.rows)in Tree.
 rewrite Tree. apply ReferenceRFStandardSources.ReferenceRFStandardSources.evaluate_selected;first exact(size_extract _ _ _).
 - apply List.Forall_forall. move=>r Member On.
   case Same:(ReferenceRFStandardSources.ReferenceRFStandardSources.control r==23817%num).
   + have Leaf:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (destination_selected_rows)Member.
     rewrite Same /= in Leaf. move/eqP:Leaf=>Leaf. rewrite Leaf. exact(actual_source_index Active).
   + have MemberG:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ destination_guards Member).
     have Off:=ReferenceCAddiwGuardExclusion.ReferenceCAddiwGuardExclusion.family_excludes tt view Logic.eq_refl Active _ MemberG ltac:(by rewrite Same).
     rewrite Off in On. discriminate On.
 - have Member:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (destination_selected_member).
   apply List.in_map_iff in Member as[r[Same Member]]. exists r. split;first exact Member. by rewrite Same.
Qed.
Theorem actual_destination:is_zero(Store.acc(23817%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. have[Valid _]:=ReferenceCAddiwSelection.ReferenceCAddiwSelection.active_instruction view Active.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(238,0)15936%num 34687%num 5 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseDestination.ReferenceBitwiseDestination.source_type view 34687%num(or_intror(or_introl Logic.eq_refl))))(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(237,127)34687%num 34688%num 5 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseDestination.ReferenceBitwiseDestination.source_type view 34688%num(or_introl Logic.eq_refl))Valid)(destination_tree Active).
 by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _).
Qed.
Definition left_port:=nth(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ReadPort 0%num[::]0%num)ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports 7.
Theorem actual_left_read:
 Store.acc 23898%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read left_port view ltac:(unfold left_port,ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports;do 7 right;left;reflexivity)). Qed.
End Actual.
Print Assumptions actual_destination.
End ReferenceCAddiwSourceFields.
