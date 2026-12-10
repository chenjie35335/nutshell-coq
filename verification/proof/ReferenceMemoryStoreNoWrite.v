From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceMemoryStoreNoWriteGuards ReferenceMemoryStoreNoWriteBindings ReferenceRFEffectSemantics ReferenceRFActiveEffect ReferenceRFActiveEffectBindings ReferenceRFSharedTypeCertificates MemoryZeroStoreInstruction.
Module ReferenceMemoryStoreNoWrite.
Module B:=ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.
Module G:=ReferenceMemoryStoreNoWriteGuards.ReferenceMemoryStoreNoWriteGuards.
Module E:=ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
Module A:=ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem inactive_rows:
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 forall config,List.Forall(fun row=>E.row_active config(ActualRegisterLane.ActualRegisterLane.lane_store view)row=false)ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows.
Proof.
 move=>[size[Bound Pattern]]config. apply List.Forall_forall. move=>row Member.
 have Covered:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ row B.guard_coverage Member.
 have Zero:is_zero(Store.acc(B.first_guard row)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { unfold B.guarded in Covered. move/orP:Covered=>[/eqP Disabled|Inside].
   - rewrite Disabled. exact(G.disabled_zero view).
   - have InMap:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Inside.
     apply List.in_map_iff in InMap as[e[Equal EM]]. rewrite -Equal. exact(G.entry_zero view size e Bound Pattern EM). }
 have Nonempty:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ row B.flags_nonempty Member.
 destruct(E.row_flags row)as[|first rest]eqn:Flags;first by [].
 unfold B.first_guard in Zero. rewrite Flags in Zero. cbn[head]in Zero.
 unfold E.row_active. rewrite Flags. cbn[all]. by rewrite Zero.
Qed.
End Actual.
Lemma apply_rows_hold config store old rows:
 List.Forall(fun row=>E.row_active config store row=false)rows ->E.apply_rows config store old rows=low 64 old.
Proof. move=>Facts. induction Facts as[|row rows Head Facts IH];first reflexivity. cbn[E.apply_rows]. by rewrite Head IH. Qed.
Theorem store_effect_hold {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) index old:
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 A.effect index(ActualRegisterLane.ActualRegisterLane.lane_store view)old=low 64 old.
Proof. move=>Pattern. exact(apply_rows_hold _ _ _ _(inactive_rows view Pattern _)). Qed.
Theorem store_transition {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) index old:
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 A.transition index(ActualRegisterLane.ActualRegisterLane.lane_store view)old=
 if is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then low 64 old else from_nat 64 0.
Proof.
 move=>Pattern. unfold A.transition. rewrite(store_effect_hold view index old Pattern).
 destruct(is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 by destruct(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Qed.
Print Assumptions store_effect_hold.
Print Assumptions store_transition.
End ReferenceMemoryStoreNoWrite.
