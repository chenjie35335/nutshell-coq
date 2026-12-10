From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ActualFlatEdgeView CSRRegisterSourceKindDecode CSRReferenceSourceGuards CSRReferenceSourceMux.
Module CSRReferenceSourceIndex.
Section Edge.
Context {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
Theorem actual_csr_index op :
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op (Store.acc 14936%num store) ->
 Store.acc 21679%num store=if is_zero(Store.acc 9772%num store) then zeros 5 else extract 19 15 (Store.acc 14936%num store).
Proof.
 move=> Class Pattern. apply (CSRReferenceSourceMux.CSRReferenceSourceMux.actual_selected_index view).
 unfold CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations in Class.
 destruct Class as [E|[E|[E|[E|[E|[E|False]]]]]];try contradiction;subst op.
 - do 5 right. by rewrite (CSRReferenceSourceGuards.CSRReferenceSourceGuards.guard_1 view Pattern).
 - do 4 right. left. by rewrite (CSRReferenceSourceGuards.CSRReferenceSourceGuards.guard_2 view Pattern).
 - do 3 right. left. by rewrite (CSRReferenceSourceGuards.CSRReferenceSourceGuards.guard_3 view Pattern).
 - do 2 right. left. by rewrite (CSRReferenceSourceGuards.CSRReferenceSourceGuards.guard_5 view Pattern).
 - do 1 right. left. by rewrite (CSRReferenceSourceGuards.CSRReferenceSourceGuards.guard_6 view Pattern).
 - do 0 right. left. by rewrite (CSRReferenceSourceGuards.CSRReferenceSourceGuards.guard_7 view Pattern).
Qed.
Corollary actual_csr_zero_index op :
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op (Store.acc 14936%num store) ->
 extract 19 15 (Store.acc 14936%num store)=zeros 5 -> Store.acc 21679%num store=zeros 5.
Proof. move=> Class Pattern Zero. rewrite (actual_csr_index op Class Pattern) Zero. by case: (is_zero(Store.acc 9772%num store)). Qed.
End Edge.
Print Assumptions actual_csr_index.
Print Assumptions actual_csr_zero_index.
End CSRReferenceSourceIndex.
