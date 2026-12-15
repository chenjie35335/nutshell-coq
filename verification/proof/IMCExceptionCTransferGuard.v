From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceMSequentialPCTypes ReferenceImmediateMuxSemantics ReferenceRFSharedTypeCertificates.
From NutProof Require IMCExceptionReferenceJumpImmediate.
From NutProof Require ReferenceBitwiseGuardExclusion DecoderMaskDisjoint UIntForwardingFacts.
Module IMCExceptionCTransferGuard.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Import ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Import IMCExceptionReferenceJumpImmediate.IMCExceptionReferenceJumpImmediate.
Local Opaque lo_module_0_stmts TE.vtyp Store.acc.
Inductive transfer := CBNEZ | CBEQZ | CJ.
Definition code op := match op with CBNEZ=>row_26682 | CBEQZ=>row_26736 | CJ=>row_26832 end.
Definition key op := guard_id (code op).
Lemma member op : List.In (code op) all_rows.
Proof. destruct op;unfold all_rows.
 - do 53 right;left;reflexivity.
 - do 54 right;left;reflexivity.
 - do 57 right;left;reflexivity.
Qed.
(* A compressed control transfer only needs the 21 earlier immediate
   selectors to be inactive. No constraint is placed on the remaining tail. *)
Definition earlier := take 21 skipped.
Lemma covered op : all(fun id=> (id \in targets) && (id != key op)) earlier=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma separate op : all (fun r=> (class_id r == key op) ||
 (andB(literal32(code op))(mask32 r) != andB(literal32 r)(mask32(code op)))) all_rows=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Lemma different op r : List.In r all_rows -> class_id r != key op ->
 is_zero(Store.acc(key op)s)=false -> is_zero(Store.acc(guard_id r)s)=true.
Proof.
 move=>Member Diff Active.
 case On:(is_zero(Store.acc(guard_id r)s));first reflexivity.
 have A:=selected_pattern (code op) view (member op) Active.
 have B:=selected_pattern r view Member On.
 have [W _]:=proj1(List.Forall_forall _ _) padded (code op) (member op).
 have [V _]:=proj1(List.Forall_forall _ _) padded r Member.
 have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32
   (low 32(Store.acc 14936%num s))(mask32(code op))(mask32 r)(size_low _ _) W V.
 have D:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (separate op) Member.
 move/negbTE:Diff=>Diff. rewrite A B in Cross. by rewrite Diff Cross eqxx in D.
Qed.

Lemma higher_clear op : is_zero(Store.acc(key op)s)=false ->
 forall id,id \in earlier -> is_zero(Store.acc id s)=true.
Proof.
 move=>Selected id Earlier.
 have Matched:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (covered op)
   (ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Earlier). move/andP:Matched=>[M Diff].
 have L:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ M.
 apply List.in_app_or in L as [Mapping|[Eq|[]]];last by subst id;rewrite(disabled_false view).
 apply List.in_map_iff in Mapping as [r [Same Member]]. subst id.
 have Off:=different op r Member Diff Selected.
 case Shape:(and_other r)=>[other|].
 - have Pending:List.In(class_statement r)(row_statements r).
   { unfold row_statements. rewrite Shape. right;right;left;reflexivity. }
   unfold class_statement in Pending. rewrite Shape in Pending.
   have Equation:=node_equation view r _ _ Member Pending.
   have LeftType:=actual_type r view (guard_id r) Member (or_introl Logic.eq_refl).
   have RightType:=actual_type r view other Member ltac:(unfold type_targets;rewrite Shape;right;right;left;reflexivity).
   have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ Equation Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
   rewrite LeftType RightType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
   cbn[LoFirrtl.ebinop_op] in Value. rewrite ?zext0 in Value.
   change(Store.acc(class_id r)s=LoCircuit.LoCircuit.fit(Fuint 1)
     (andB(Store.acc(guard_id r)s)(Store.acc other s)))in Value.
   rewrite Value UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB.
   move:Off. case:(Store.acc(guard_id r)s)=>[|[] tail];first reflexivity.
   + by move=>Impossible;discriminate Impossible.
   + reflexivity.
 - have Same:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ simple_classes Member.
   rewrite Shape in Same. move/eqP:Same=>Same. by rewrite Same.
Qed.
End Actual.
End IMCExceptionCTransferGuard.
