From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require CompressedMemoryDecodeSelection ParameterizedRFTransitionCone DecoderMaskProjection.
From NutProof Require ADDRecordedWritebackFields CompressedMemoryRawSourceFields.
Module CompressedStoreRecordedNoWrite.
Theorem recorded_no_write choices k states tokens stores(History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner issue op:
 stores owner=Some issue ->CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=true ->CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 8378%num issue) ->Store.acc 8333%num issue=[::false].
Proof. move=>At StoreKind Pattern.
 have[enqueue[source[Earlier[Event[Word[RD[WEN[Function FU]]]]]]]]:=ADDRecordedWritebackFields.ADDRecordedWritebackFields.recorded_fields choices k states tokens stores History owner issue At.
 destruct Event as[older[inputs[past[origins[view[Prefix[Same Captured]]]]]]]. subst source.
 have RawPattern:CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite Word /CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !DecoderMaskProjection.DecoderMaskProjection.low_andB(low_low _(Logic.eq_refl true:64<=64))in Pattern. unfold CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern. rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB. exact Pattern. }
 have Disabled:=CompressedMemoryRawSourceFields.CompressedMemoryRawSourceFields.actual_write_port view op RawPattern.
 rewrite StoreKind andbF in Disabled. by rewrite WEN Disabled.
Qed.
Print Assumptions recorded_no_write.
End CompressedStoreRecordedNoWrite.
