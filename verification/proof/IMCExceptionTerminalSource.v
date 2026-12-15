From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionOwnerDecision IMCExceptionReferenceFaultKey
 IMCExceptionReferenceOriginPartition IMCExceptionReferenceWord.
Module IMCExceptionTerminalSource.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionOwnerDecision.IMCExceptionOwnerDecision.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionReferenceFaultKey.IMCExceptionReferenceFaultKey.
Import IMCExceptionReferenceOriginPartition.IMCExceptionReferenceOriginPartition.
Import IMCExceptionReferenceFaultAddress.IMCExceptionReferenceFaultAddress.
Local Opaque Store.acc TE.vtyp.
Definition ordinary_trigger (r:Store.t) i :=
 source_pattern i (Store.acc 9773%num r) /\ sum_condition i r.
Definition supported_halfword (r:Store.t) :=
 ~omitted_word (Store.acc 9773%num r).

Lemma raw_trigger {choices p prev inputs states} (view:edge_view choices p prev inputs states) i :
 selected_fault(lane_store view)i -> ordinary_trigger(lane_store view)i.
Proof.
 move=>[Key Cond]. split;last exact(proj1(event_condition_sum view i) Cond).
 have [_ [_ Raw]]:=IMCExceptionReferenceWord.IMCExceptionReferenceWord.selected_raw view i Key.
 have Match:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern
    (IMCExceptionFaultRows.IMCExceptionFaultRows.selected i) view (selected_member i) Key.
 rewrite Raw (low_low _ (leqnn 32)) in Match.
 have Keep:=andB1 (low 32(Store.acc 9773%num(lane_store view))). rewrite size_low in Keep.
 destruct i;try exact Match.
 - rewrite /source_pattern -Keep. exact Match.
 - rewrite /source_pattern -Keep. exact Match.
Qed.
End IMCExceptionTerminalSource.
