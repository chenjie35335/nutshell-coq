From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceCLWSPGuardExclusion ReferenceCLDSPGuardExclusion CompressedMemoryDecodeSelection ReferenceCBasicImmediateGuardExclusion ReferenceRFStandardSources ReferenceBitwiseDestination ReferenceBitwiseImmediateI ReferenceRFStandardSourceLeaves ReferenceRFIndexedRead.
Module ReferenceCompressedSPLoadDestination.
Module O.
Inductive operation:=CLWSP|CLDSP.
End O.
Module F.
Definition guard op:=match op with O.CLWSP=>27790%num|O.CLDSP=>24778%num end.
Theorem active_instruction{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof. destruct op;[exact(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.active_instruction view CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLWSP)|exact(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.active_instruction view CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLDSP)]. Qed.
End F.
Module X.
Theorem family_excludes{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(F.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->forall id,List.In id ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.targets ->id!=F.guard op ->Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof. destruct op;[exact(ReferenceCLWSPGuardExclusion.ReferenceCLWSPGuardExclusion.family_excludes view)|exact(ReferenceCLDSPGuardExclusion.ReferenceCLDSPGuardExclusion.family_excludes view)]. Qed.
End X.







Definition selected_leaf op:VarOrder.T:=match op with O.CLWSP=>40256%num|O.CLDSP=>40234%num end.
Lemma source_selected_rows op:all(fun r=>(ReferenceRFStandardSources.ReferenceRFStandardSources.control r!=F.guard op)||(ReferenceRFStandardSources.ReferenceRFStandardSources.leaf r==selected_leaf op))ReferenceRFStandardSources.ReferenceRFStandardSources.rows0=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma source_selected_member op:F.guard op \in map ReferenceRFStandardSources.ReferenceRFStandardSources.control ReferenceRFStandardSources.ReferenceRFStandardSources.rows0=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma source_guards:all(fun r=>ReferenceRFStandardSources.ReferenceRFStandardSources.control r \in ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.targets)ReferenceRFStandardSources.ReferenceRFStandardSources.rows0=true.
Proof. vm_compute;reflexivity. Qed.
Lemma destination_selected_rows op:all(fun r=>(ReferenceRFStandardSources.ReferenceRFStandardSources.control r!=F.guard op)||(ReferenceRFStandardSources.ReferenceRFStandardSources.leaf r==21679%num))ReferenceBitwiseDestination.ReferenceBitwiseDestination.rows=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma destination_selected_member op:F.guard op \in map ReferenceRFStandardSources.ReferenceRFStandardSources.control ReferenceBitwiseDestination.ReferenceBitwiseDestination.rows=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma destination_guards:all(fun r=>ReferenceRFStandardSources.ReferenceRFStandardSources.control r \in ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.targets)ReferenceBitwiseDestination.ReferenceBitwiseDestination.rows=true.
Proof. vm_compute;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma selected_leaf_value op:Store.acc(selected_leaf op)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. destruct op;[exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.leaf_40256 view)|exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.leaf_40234 view)]. Qed.
Lemma source_tree op:is_zero(Store.acc(F.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 40182%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have Ready:List.Forall(ReferenceRFStandardSources.ReferenceRFStandardSources.ready(ActualRegisterLane.ActualRegisterLane.lane_store view))ReferenceRFStandardSources.ReferenceRFStandardSources.rows0.
 { apply List.Forall_forall. move=>r Member. exact(ReferenceRFStandardSources.ReferenceRFStandardSources.row_value view false r Member). }
 have Tree:=ReferenceRFStandardSources.ReferenceRFStandardSources.tree_evaluate _ _ Ready(ReferenceRFStandardSources.ReferenceRFStandardSources.connected_rows false).
 change(Store.acc 40182%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=ReferenceRFStandardSources.ReferenceRFStandardSources.evaluate(ActualRegisterLane.ActualRegisterLane.lane_store view)ReferenceRFStandardSources.ReferenceRFStandardSources.rows0)in Tree.
 rewrite Tree. apply ReferenceRFStandardSources.ReferenceRFStandardSources.evaluate_selected;first exact(size_extract _ _ _).
 - apply List.Forall_forall. move=>r Member On.
   case Same:(ReferenceRFStandardSources.ReferenceRFStandardSources.control r==F.guard op).
   + have Leaf:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (source_selected_rows op)Member.
     rewrite Same /= in Leaf. move/eqP:Leaf=>Leaf. rewrite Leaf. exact(selected_leaf_value op).
   + have MemberG:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ source_guards Member).
     have Off:=X.family_excludes view op Active _ MemberG ltac:(by rewrite Same).
     rewrite Off in On. discriminate On.
 - have Member:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (source_selected_member op).
   apply List.in_map_iff in Member as[r[Same Member]]. exists r. split;first exact Member. by rewrite Same.
Qed.
Theorem actual_source_index op:is_zero(Store.acc(F.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 21679%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. have[Valid Decode]:=F.active_instruction view op Active.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(190,47)21679%num 40181%num 5 Logic.eq_refl Logic.eq_refl(ReferenceRFStandardSources.ReferenceRFStandardSources.source_type view false 40181%num(or_intror(or_introl Logic.eq_refl))))(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(190,46)40181%num 40182%num 5 Logic.eq_refl Logic.eq_refl(ReferenceRFStandardSources.ReferenceRFStandardSources.source_type view false 40182%num(or_introl Logic.eq_refl))Valid)(source_tree op Active)Decode.
 by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _).
Qed.
Lemma destination_tree op:is_zero(Store.acc(F.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 34688%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have Ready:List.Forall(ReferenceRFStandardSources.ReferenceRFStandardSources.ready(ActualRegisterLane.ActualRegisterLane.lane_store view))ReferenceBitwiseDestination.ReferenceBitwiseDestination.rows.
 { apply List.Forall_forall. move=>r Member. exact(ReferenceBitwiseDestination.ReferenceBitwiseDestination.row_value view r Member). }
 have Tree:=ReferenceRFStandardSources.ReferenceRFStandardSources.tree_evaluate _ _ Ready ReferenceBitwiseDestination.ReferenceBitwiseDestination.connected_rows.
 change(Store.acc 34688%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=ReferenceRFStandardSources.ReferenceRFStandardSources.evaluate(ActualRegisterLane.ActualRegisterLane.lane_store view)ReferenceBitwiseDestination.ReferenceBitwiseDestination.rows)in Tree.
 rewrite Tree. apply ReferenceRFStandardSources.ReferenceRFStandardSources.evaluate_selected;first exact(size_extract _ _ _).
 - apply List.Forall_forall. move=>r Member On.
   case Same:(ReferenceRFStandardSources.ReferenceRFStandardSources.control r==F.guard op).
   + have Leaf:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (destination_selected_rows op)Member.
     rewrite Same /= in Leaf. move/eqP:Leaf=>Leaf. rewrite Leaf. exact(actual_source_index op Active).
   + have MemberG:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ destination_guards Member).
     have Off:=X.family_excludes view op Active _ MemberG ltac:(by rewrite Same).
     rewrite Off in On. discriminate On.
 - have Member:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (destination_selected_member op).
   apply List.in_map_iff in Member as[r[Same Member]]. exists r. split;first exact Member. by rewrite Same.
Qed.
Theorem actual_destination op:is_zero(Store.acc(F.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. have[Valid _]:=F.active_instruction view op Active.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(238,0)15936%num 34687%num 5 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseDestination.ReferenceBitwiseDestination.source_type view 34687%num(or_intror(or_introl Logic.eq_refl))))(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(237,127)34687%num 34688%num 5 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseDestination.ReferenceBitwiseDestination.source_type view 34688%num(or_introl Logic.eq_refl))Valid)(destination_tree op Active).
 by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _).
Qed.
End Actual.
End ReferenceCompressedSPLoadDestination.
