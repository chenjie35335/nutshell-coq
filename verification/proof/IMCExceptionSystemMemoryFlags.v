From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTHalfRequestAlignment DUTWordRequestAlignment DUTDoubleRequestAlignment.
From NutProof Require IMCExceptionSystemMemoryRow IMCExceptionSystemMemoryInner IMCExceptionReferenceFaultAddress
 IMCExceptionFaultAddressWire IMCExceptionLSUWinners IMCExceptionReferenceOriginWinning.
Module IMCExceptionSystemMemoryFlags.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionSystemMemoryRow.IMCExceptionSystemMemoryRow.
Import IMCExceptionSystemMemoryInner.IMCExceptionSystemMemoryInner.
Import IMCExceptionReferenceFaultAddress.IMCExceptionReferenceFaultAddress.
Import IMCExceptionReferenceOriginRows.IMCExceptionReferenceOriginRows.
Import IMCExceptionReferenceOriginWinning.IMCExceptionReferenceOriginWinning.
Import IMCExceptionSystemWinners.IMCExceptionSystemWinners.
Local Opaque Store.acc TE.vtyp.

Lemma sum_low i s : memory i -> sum_condition i s ->
 is_zero (low (width_code i) (effective s))=false.
Proof.
 destruct i;cbn [memory width_code];intros Mem Cond;try contradiction;
 first [rewrite (@low_as_extract 1 _ Logic.eq_refl)
       |rewrite (@low_as_extract 2 _ Logic.eq_refl)
       |rewrite (@low_as_extract 3 _ Logic.eq_refl)];exact Cond.
Qed.

Section EX.
Context {choices k prev inputs states}
 (ex:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) prev inputs states).
Local Notation d := (lane_store ex).
Local Notation addr := (Store.acc 44957%num d).

(* Only the low 1, 2 or 3 address bits enter the decoder. No assumption
   on the upper word, canonicality or trap value is needed here. *)
Lemma inner_low i r :
 memory i -> low 39 (Store.acc 43615%num d)=low 39 (effective r) ->
 sum_condition i r -> (low (width_code i) addr == zeros (width_code i))=false.
Proof.
 move=> Mem Eq Cond.
 have Bound:width_code i<=39 by destruct i.
 rewrite (IMCExceptionFaultAddressWire.IMCExceptionFaultAddressWire.full ex)
   (low_low _ (Logic.eq_refl true:39<=64)) in Eq.
 have Low:=f_equal (low (width_code i)) Eq.
 rewrite !(low_low _ Bound) in Low.
 have Failed:=sum_low i r Mem Cond.
 rewrite Low. case Aligned:(low (width_code i) (effective r)==zeros (width_code i));last reflexivity.
 rewrite (eqP Aligned) in Failed. destruct i;discriminate Failed.
Qed.

Lemma raw_flags w n :
 n= 1 \/ n= 2 \/ n=3 ->
 Store.acc 45519%num d=[::w] -> Store.acc 45319%num d=from_nat 2 n ->
 Store.acc 44959%num d=[::true] -> Store.acc 44941%num d=[::false] ->
 (low n addr==zeros n)=false ->
 Store.acc 45248%num d=[::~~w && ~~false] /\ Store.acc 45247%num d=[::w || false].
Proof.
 move=> Size Write Bits Active Atomic Fail.
 destruct Size as [E|[E|E]];subst n.
 - exact (conj (DUTHalfRequestAlignment.DUTHalfRequestAlignment.value_45248 ex w false Write Bits Active Atomic Fail)
               (DUTHalfRequestAlignment.DUTHalfRequestAlignment.value_45247 ex w false Write Bits Active Atomic Fail)).
 - exact (conj (DUTWordRequestAlignment.DUTWordRequestAlignment.value_45248 ex w false Write Bits Active Atomic Fail)
               (DUTWordRequestAlignment.DUTWordRequestAlignment.value_45247 ex w false Write Bits Active Atomic Fail)).
 - exact (conj (DUTDoubleRequestAlignment.DUTDoubleRequestAlignment.value_45248 ex w false Write Bits Active Atomic Fail)
               (DUTDoubleRequestAlignment.DUTDoubleRequestAlignment.value_45247 ex w false Write Bits Active Atomic Fail)).
Qed.

Ltac flag_member := apply DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.member_pending;
 cbn [DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.statements List.In];tauto.
Ltac flag_type := apply DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wire_type;
 cbn [DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wires List.In];tauto.

Theorem flags_from_low i :
 memory i -> Store.acc 44938%num d=zeros 3 ->
 Store.acc 8009%num d=[::true] -> Store.acc 7951%num d=[::false] ->
 Store.acc 7967%num d=from_nat 3 1 -> Store.acc 7966%num d=from_nat 7 (function_code i) ->
 (low (width_code i) addr == zeros (width_code i))=false ->
 Store.acc 44972%num d=[::~~writes i] /\ Store.acc 44971%num d=[::writes i].
Proof.
 move=> Mem Idle Live Flush FU Fn Failed.
 have Code:extract 5 5 (from_nat 7 (function_code i))=[::false] by destruct i;reflexivity.
 have Write:extract 3 3 (from_nat 7 (function_code i))=[::writes i] by destruct i;reflexivity.
 have Bits:extract 1 0 (from_nat 7 (function_code i))=from_nat 2 (width_code i) by destruct i;reflexivity.
 have [W [S [V A]]]:=inner_controls ex (from_nat 7 (function_code i))
    ltac:(by rewrite size_from_nat) Code Idle Live Flush FU Fn.
 rewrite Write in W. rewrite Bits in S.
 have Size:width_code i= 1 \/ width_code i= 2 \/ width_code i=3.
 { destruct i;cbn[memory width_code] in Mem |- *;intuition. }
 have [L B]:=raw_flags _ _ Size W S V A Failed.
 rewrite (lane_reference_connection ex 44972%num 45248%num 1 ltac:(flag_member) ltac:(flag_type))
    (lane_reference_connection ex 44971%num 45247%num 1 ltac:(flag_member) ltac:(flag_type)) L B.
 destruct (writes i);split;reflexivity.
Qed.

Theorem actual_flags i r :
 memory i -> Store.acc 44938%num d=zeros 3 ->
 Store.acc 8009%num d=[::true] -> Store.acc 7951%num d=[::false] ->
 Store.acc 7967%num d=from_nat 3 1 -> Store.acc 7966%num d=from_nat 7 (function_code i) ->
 low 39 (Store.acc 43615%num d)=low 39 (effective r) -> sum_condition i r ->
 Store.acc 44972%num d=[::~~writes i] /\ Store.acc 44971%num d=[::writes i].
Proof.
 move=>Mem Idle Live Flush FU Fn Eq Cond.
 exact(flags_from_low i Mem Idle Live Flush FU Fn (inner_low i r Mem Eq Cond)).
Qed.

Theorem winner_from_low tokens stores owner i :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 memory i -> Store.acc 44938%num d=zeros 3 ->
 Store.acc 8009%num d=[::true] -> Store.acc 7951%num d=[::false] ->
 Store.acc 7967%num d=from_nat 3 1 -> Store.acc 7966%num d=from_nat 7 (function_code i) ->
 (low (width_code i) addr == zeros (width_code i))=false ->
 Store.acc 42038%num d=[::true] /\ dut_selected ex (priority_index i).
Proof.
 move=> Origin Slot Mem Idle Live Flush FU Fn Failed.
 have [L B]:=flags_from_low i Mem Idle Live Flush FU Fn Failed.
 have Index:priority_index i=(if writes i then 5 else 4) by destruct i;cbn [memory] in Mem;try contradiction;reflexivity.
 rewrite Index. case W:(writes i) in L,B |- *.
 - exact (IMCExceptionLSUWinners.IMCExceptionLSUWinners.bad_store
     ex tokens stores owner Origin Slot FU B).
 - exact (IMCExceptionLSUWinners.IMCExceptionLSUWinners.bad_load
     ex tokens stores owner Origin Slot FU L B).
Qed.
Theorem winner {p old sample future} (obs:edge_view choices p old sample future)
 tokens stores owner i :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 memory i -> Store.acc 44938%num d=zeros 3 ->
 Store.acc 8009%num d=[::true] -> Store.acc 7951%num d=[::false] ->
 Store.acc 7967%num d=from_nat 3 1 -> Store.acc 7966%num d=from_nat 7 (function_code i) ->
 low 39 (Store.acc 43615%num d)=low 39 (effective (lane_store obs)) ->
 event_condition i (lane_store obs) ->
 Store.acc 42038%num d=[::true] /\ dut_selected ex (priority_index i).
Proof.
 move=>Origin Slot Mem Idle Live Flush FU Fn Eq Cond.
 exact(winner_from_low tokens stores owner i Origin Slot Mem Idle Live Flush FU Fn
   (inner_low i _ Mem Eq (proj1(event_condition_sum obs i)Cond))).
Qed.
End EX.
Print Assumptions winner_from_low.
Print Assumptions actual_flags.
Print Assumptions winner.
End IMCExceptionSystemMemoryFlags.
