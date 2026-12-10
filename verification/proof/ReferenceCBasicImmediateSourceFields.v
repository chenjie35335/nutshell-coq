From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceCBasicImmediateGuardExclusion ReferenceRFStandardSources ReferenceBitwiseDestination ReferenceBitwiseImmediateI ReferenceRFStandardSourceLeaves ReferenceRFIndexedRead.
Module ReferenceCBasicImmediateSourceFields.
Module O:=CBasicImmediateSelection.CBasicImmediateSelection.
Module F:=CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.
Module X:=ReferenceCBasicImmediateGuardExclusion.ReferenceCBasicImmediateGuardExclusion.
Module G:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.
Module S:=ReferenceRFStandardSources.ReferenceRFStandardSources.
Module D:=ReferenceBitwiseDestination.ReferenceBitwiseDestination.
Module I:=ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module TFN:=LoFormalNodeEquations.LoFormalNodeEquations.
Definition selected_leaf op:VarOrder.T:=match op with O.CADDI=>40246%num|O.CLI=>40250%num|O.CLUI=>40248%num end.
Lemma source_selected_rows op:all(fun r=>(S.control r!=F.guard op)||(S.leaf r==selected_leaf op))S.rows0=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma source_selected_member op:F.guard op \in map S.control S.rows0=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma source_guards:all(fun r=>S.control r \in G.targets)S.rows0=true.
Proof. vm_compute;reflexivity. Qed.
Lemma destination_selected_rows op:all(fun r=>(S.control r!=F.guard op)||(S.leaf r==21679%num))D.rows=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma destination_selected_member op:F.guard op \in map S.control D.rows=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma destination_guards:all(fun r=>S.control r \in G.targets)D.rows=true.
Proof. vm_compute;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma selected_leaf_value op:Store.acc(selected_leaf op)(L.lane_store view)=extract 11 7(Store.acc 14936%num(L.lane_store view)).
Proof. destruct op;[exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.leaf_40246 view)|exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.leaf_40250 view)|exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.leaf_40248 view)]. Qed.
Lemma source_tree op:is_zero(Store.acc(F.guard op)(L.lane_store view))=false ->
 Store.acc 40182%num(L.lane_store view)=extract 11 7(Store.acc 14936%num(L.lane_store view)).
Proof.
 move=>Active.
 have Ready:List.Forall(S.ready(L.lane_store view))S.rows0.
 { apply List.Forall_forall. move=>r Member. exact(S.row_value view false r Member). }
 have Tree:=S.tree_evaluate _ _ Ready(S.connected_rows false).
 change(Store.acc 40182%num(L.lane_store view)=S.evaluate(L.lane_store view)S.rows0)in Tree.
 rewrite Tree. apply S.evaluate_selected;first exact(size_extract _ _ _).
 - apply List.Forall_forall. move=>r Member On.
   case Same:(S.control r==F.guard op).
   + have Leaf:=TFN.all_list_member _ _ _ _ (source_selected_rows op)Member.
     rewrite Same /= in Leaf. move/eqP:Leaf=>Leaf. rewrite Leaf. exact(selected_leaf_value op).
   + have MemberG:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (TFN.all_list_member _ _ _ _ source_guards Member).
     have Off:=X.family_excludes view op Active _ MemberG ltac:(by rewrite Same).
     rewrite Off in On. discriminate On.
 - have Member:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (source_selected_member op).
   apply List.in_map_iff in Member as[r[Same Member]]. exists r. split;first exact Member. by rewrite Same.
Qed.
Theorem actual_source_index op:is_zero(Store.acc(F.guard op)(L.lane_store view))=false ->
 Store.acc 21679%num(L.lane_store view)=extract 11 7(Store.acc 9773%num(L.lane_store view)).
Proof.
 move=>Active. have[Valid Decode]:=F.active_instruction view op Active.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(190,47)21679%num 40181%num 5 Logic.eq_refl Logic.eq_refl(S.source_type view false 40181%num(or_intror(or_introl Logic.eq_refl))))(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(190,46)40181%num 40182%num 5 Logic.eq_refl Logic.eq_refl(S.source_type view false 40182%num(or_introl Logic.eq_refl))Valid)(source_tree op Active)Decode.
 by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _).
Qed.
Lemma destination_tree op:is_zero(Store.acc(F.guard op)(L.lane_store view))=false ->
 Store.acc 34688%num(L.lane_store view)=extract 11 7(Store.acc 9773%num(L.lane_store view)).
Proof.
 move=>Active.
 have Ready:List.Forall(S.ready(L.lane_store view))D.rows.
 { apply List.Forall_forall. move=>r Member. exact(D.row_value view r Member). }
 have Tree:=S.tree_evaluate _ _ Ready D.connected_rows.
 change(Store.acc 34688%num(L.lane_store view)=S.evaluate(L.lane_store view)D.rows)in Tree.
 rewrite Tree. apply S.evaluate_selected;first exact(size_extract _ _ _).
 - apply List.Forall_forall. move=>r Member On.
   case Same:(S.control r==F.guard op).
   + have Leaf:=TFN.all_list_member _ _ _ _ (destination_selected_rows op)Member.
     rewrite Same /= in Leaf. move/eqP:Leaf=>Leaf. rewrite Leaf. exact(actual_source_index op Active).
   + have MemberG:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (TFN.all_list_member _ _ _ _ destination_guards Member).
     have Off:=X.family_excludes view op Active _ MemberG ltac:(by rewrite Same).
     rewrite Off in On. discriminate On.
 - have Member:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (destination_selected_member op).
   apply List.in_map_iff in Member as[r[Same Member]]. exists r. split;first exact Member. by rewrite Same.
Qed.
Theorem actual_destination op:is_zero(Store.acc(F.guard op)(L.lane_store view))=false ->
 Store.acc 15936%num(L.lane_store view)=extract 11 7(Store.acc 9773%num(L.lane_store view)).
Proof.
 move=>Active. have[Valid _]:=F.active_instruction view op Active.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(238,0)15936%num 34687%num 5 Logic.eq_refl Logic.eq_refl(D.source_type view 34687%num(or_intror(or_introl Logic.eq_refl))))(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(237,127)34687%num 34688%num 5 Logic.eq_refl Logic.eq_refl(D.source_type view 34688%num(or_introl Logic.eq_refl))Valid)(destination_tree op Active).
 by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _).
Qed.
Definition left_port:=nth(I.ReadPort 0%num[::]0%num)I.ports 7.
Theorem actual_left_read:
 Store.acc 23898%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(I.bank_identifier(to_nat(Store.acc 15936%num(L.lane_store view))))(L.lane_store view)).
Proof. exact(ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read left_port view ltac:(unfold left_port,I.ports;do 7 right;left;reflexivity)). Qed.
End Actual.
End ReferenceCBasicImmediateSourceFields.
