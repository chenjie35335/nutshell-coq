From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CompressedMemoryDecodeSelection ReferenceCompressedMemoryGuardExclusion ReferenceBitwiseGuardExclusion ReferenceMemoryStoreNoWriteGuards ReferenceMemoryStoreNoWriteBindings ReferenceRFEffectSemantics ReferenceRFActiveEffect ReferenceRFActiveEffectBindings ReferenceRFSharedTypeCertificates MemoryZeroStoreInstruction.
Module ReferenceCompressedStoreNoWrite.
Lemma store_row_guards op:CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=true ->
 all(fun row=>(ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.first_guard row \in ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets)&&(ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.first_guard row!=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op))ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows=true.
Proof. destruct op;move=>Store;try discriminate Store;vm_compute;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem inactive_rows op:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=true ->is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 forall config,List.Forall(fun row=>ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.row_active config(ActualRegisterLane.ActualRegisterLane.lane_store view)row=false)ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows.
Proof.
 move=>StoreKind Selected config. apply List.Forall_forall. move=>row Member.
 have Facts:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (store_row_guards op StoreKind)Member.
 move/andP:Facts=>[Target Different].
 have Zero:is_zero(Store.acc(ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.first_guard row)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite(ReferenceCompressedMemoryGuardExclusion.ReferenceCompressedMemoryGuardExclusion.family_excludes op view Logic.eq_refl Selected (ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.first_guard row)(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Target)Different). reflexivity. }
 have Nonempty:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ row ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.flags_nonempty Member.
 destruct(ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.row_flags row)as[|first rest]eqn:Flags;first by [].
 unfold ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.first_guard in Zero. rewrite Flags in Zero. cbn[head]in Zero.
 unfold ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.row_active. rewrite Flags. cbn[all]. by rewrite Zero.
Qed.
End Actual.
Lemma apply_rows_hold config store old rows:
 List.Forall(fun row=>ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.row_active config store row=false)rows ->ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.apply_rows config store old rows=low 64 old.
Proof. move=>Facts. induction Facts as[|row rows Head Facts IH];first reflexivity. cbn[ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.apply_rows]. by rewrite Head IH. Qed.
Theorem store_effect_hold {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op index old:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=true ->is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 ReferenceRFActiveEffect.ReferenceRFActiveEffect.effect index(ActualRegisterLane.ActualRegisterLane.lane_store view)old=low 64 old.
Proof. move=>StoreKind Selected. exact(apply_rows_hold _ _ _ _(inactive_rows view op StoreKind Selected _)). Qed.
Theorem store_transition {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op index old:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=true ->is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 ReferenceRFActiveEffect.ReferenceRFActiveEffect.transition index(ActualRegisterLane.ActualRegisterLane.lane_store view)old=
 if is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then low 64 old else from_nat 64 0.
Proof.
 move=>StoreKind Selected. unfold ReferenceRFActiveEffect.ReferenceRFActiveEffect.transition. rewrite(store_effect_hold view op index old StoreKind Selected).
 destruct(is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 by destruct(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Qed.
Print Assumptions store_effect_hold.
Print Assumptions store_transition.
End ReferenceCompressedStoreNoWrite.
