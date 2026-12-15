From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require DUTLoadLatchValues DUTLoadByteOffsetSelect DUTLoadNarrowFormatSelect DUTLoadFormatGuards ReferenceLDDataShape DUTLoadResultRoute.
Module LoadNarrowLatchedResponseFormat.









Lemma shift_agreement offset address word:
 size word=64 ->low 3 address=from_nat 3(NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.code offset) ->NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.shifted offset word=NutProof.ReferenceLDDataShape.ReferenceLDDataShape.read_shift address word.
Proof.
 move=>Width Word. unfold NutProof.ReferenceLDDataShape.ReferenceLDDataShape.read_shift. rewrite Word.
 have Amount:to_nat(cat(zeros 3)(from_nat 3(NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.code offset)))=8*NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.code offset by destruct offset;reflexivity.
 have Bound:8*NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.code offset<=size word by rewrite Width;destruct offset.
 rewrite Amount(@shrB_cat word (8*NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.code offset) Bound).
 have Low:low 64 word=word by rewrite -{1}Width low_size.
 unfold NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.shifted,extract,zext. rewrite Low Width. destruct offset;reflexivity.
Qed.
Theorem actual_latched_format choices phase0 phase1 previous i0 s0 i1 s1
 (response:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase0 previous i0 s0)
 (slot:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase1 s0 i1 s1)kind:
 Store.acc 44954%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store slot)=from_nat 7(NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.code kind) ->
 Store.acc 45303%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store slot)=NutProof.DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate kind
  (NutProof.ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc 44957%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store response))(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 1064%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store response)))).
Proof.
 move=>Function.
 have[Raw Address]:=DUTLoadLatchValues.DUTLoadLatchValues.actual_raw_capture choices phase0 phase1 previous i0 s0 i1 s1 response slot.
 have[offset[OffsetWord OffsetData]]:=NutProof.DUTLoadByteOffsetSelect.DUTLoadByteOffsetSelect.actual_offset_cases slot.
 have Low:low 3(Store.acc 44957%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store response))=from_nat 3(NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.code offset).
 { rewrite Address NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:3<= 64))in OffsetWord. exact OffsetWord. }
 rewrite(NutProof.DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.actual_narrow_format slot kind Function)OffsetData Raw.
 have Width:size(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 1064%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store response)))=64 by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 by rewrite(shift_agreement offset _ _ Width Low).
Qed.
Theorem actual_partial_wb_format choices phase0 phase1 phase2 previous i0 s0 i1 s1 i2 s2
 (response:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase0 previous i0 s0)
 (slot:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase1 s0 i1 s1)
 (writeback:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase2 s1 i2 s2)kind:
 Store.acc 44954%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store slot)=from_nat 7(NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.code kind) ->
 is_zero(Store.acc 44996%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store slot))=true ->
 is_zero(Store.acc 44998%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store slot))=true ->
 Store.acc 45304%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store slot)=[::true] ->
 is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store slot))=false ->
 Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store slot)=from_nat 3 1 ->
 Store.acc 8025%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store writeback)=NutProof.DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate kind
  (NutProof.ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc 44957%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store response))(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 1064%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store response)))).
Proof.
 move=>Function Atomic SC Partial Consume FU.
 rewrite(DUTLoadResultRoute.DUTLoadResultRoute.actual_fu1_writeback choices phase1 phase2 s0 i1 s1 i2 s2 slot writeback Consume FU).
 unfold DUTLoadResultRoute.DUTLoadResultRoute.selected_data. rewrite Atomic SC Partial.
 rewrite(actual_latched_format choices phase0 phase1 previous i0 s0 i1 s1 response slot kind Function).
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(NutProof.DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate_size kind _).
Qed.
End LoadNarrowLatchedResponseFormat.
Print Assumptions LoadNarrowLatchedResponseFormat.actual_latched_format.
Print Assumptions LoadNarrowLatchedResponseFormat.actual_partial_wb_format.
