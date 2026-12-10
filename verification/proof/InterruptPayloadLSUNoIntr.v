(* Old frozen FIRRTL semantics intermediate evidence; rebuild required under Ucvt-fixed ABI. *)
From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require InterruptPayloadCapturedFU InterruptPayloadScalarCircuit DUTQueueNoSecondCapture.
Module InterruptPayloadLSUNoIntr.
Lemma raw_field_same field : field < 12 ->
 InterruptPayloadScalarCircuit.InterruptPayloadScalarCircuit.raw_field field = InterruptPayloadQueueWrite.InterruptPayloadQueueWrite.input0_field field.
Proof. do 12 (case:field=>[|field];first reflexivity). move/ltP=>Bad;lia. Qed.
Lemma ex_field_same field : field < 12 ->
 InterruptPayloadScalarCircuit.InterruptPayloadScalarCircuit.ex_field field = InterruptPayloadEXHistory.InterruptPayloadEXHistory.sink field.
Proof. do 12 (case:field=>[|field];first reflexivity). move/ltP=>Bad;lia. Qed.
Theorem same_owner_lsu_no_intr choices k states tokens stores previous inputs
 (current:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states) owner :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store current)=from_nat 3 1 ->
 Store.acc 42657%num(ActualRegisterLane.ActualRegisterLane.lane_store current)=[::false].
Proof.
 move=>History Slot CurrentFU.
 have [issue [enqueue [second [source [At [Issue [Earlier [Capture [Word [Function [FU Payload]]]]]]]]]]]:=InterruptPayloadCapturedFU.InterruptPayloadCapturedFU.same_history_captured_fu choices k states tokens stores previous inputs current owner History Slot.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first choices enqueue second source Capture.
 subst second.
 destruct Capture as [older [source_inputs [source_states [origins [source_view [SourceHistory [Same Rest]]]]]]].
 subst source.
 have SourceFU:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view))=from_nat 3 1 by rewrite -FU CurrentFU.
 have Clear:=InterruptPayloadScalarCircuit.InterruptPayloadScalarCircuit.source_fu_one_clear source_view SourceFU.
 have Raw:=InterruptPayloadScalarCircuit.InterruptPayloadScalarCircuit.decoder_zero source_view Clear.
 apply(InterruptPayloadScalarCircuit.InterruptPayloadScalarCircuit.raise_intr_zero current).
 move=>field Bound. have Small:field<16 by apply (ltn_trans Bound);done.
 rewrite(ex_field_same field Bound)(Payload field Small).
 rewrite -(raw_field_same field Bound)(Raw field Bound).
 reflexivity.
Qed.
Print Assumptions same_owner_lsu_no_intr.
End InterruptPayloadLSUNoIntr.
