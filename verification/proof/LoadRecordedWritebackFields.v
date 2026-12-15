From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ADDRecordedWritebackFields DUTLoadCaptureWritebackFields DUTRawRegisterIndex DUTRawRegisterIndexSemantics MemoryOrdinaryLoadInstruction.
Module LoadRecordedWritebackFields.






Theorem actual_recorded_fields choices k states tokens stores owner issue size:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->stores owner=Some issue ->
 Store.acc 8337%num issue=from_nat 3 1 ->size<7 ->MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern size(Store.acc 8378%num issue) ->
 Store.acc 8332%num issue=extract 11 7(Store.acc 8378%num issue) /\Store.acc 8333%num issue=[::true].
Proof.
 move=>History Recorded Unit Bound Pattern.
 have[enqueue[source[Earlier[Capture[Word[RD[WEN[Function FU]]]]]]]]:=
  ADDRecordedWritebackFields.ADDRecordedWritebackFields.recorded_fields choices k states tokens stores History owner issue Recorded.
 destruct Capture as[older[inputs[past[origins[view[Prefix[Same Captured]]]]]]]. subst source.
 have Raw:=DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view.
 have RawPattern:MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern size(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite Word Raw ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Pattern.
   unfold MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern in Pattern|-*. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:32<=64))in Pattern. exact Pattern. }
 have InputFU:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1 by rewrite -FU Unit.
 have[Destination Enabled]:=DUTLoadCaptureWritebackFields.DUTLoadCaptureWritebackFields.actual_load_writeback_fields view size Bound RawPattern InputFU.
 split.
 - rewrite RD Destination(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (size_extract 11 7 _))Word Raw ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
   symmetry. exact(DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64 _ 11 7(erefl true:11<64)).
 - rewrite WEN Enabled. reflexivity.
Qed.
Print Assumptions actual_recorded_fields.
End LoadRecordedWritebackFields.
