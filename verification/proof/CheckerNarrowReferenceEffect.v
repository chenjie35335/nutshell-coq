From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualRegisterLane.
From NutProof Require ReferenceNarrowRowEffect ReferenceNarrowLoadDataShape ReferenceNarrowLoadDataMasks ReferenceNarrowLoadOperandSum DUTLoadFormatGuards DUTLoadNarrowFormatSelect ReferenceLDDataShape ReferenceRFActiveEffect.
Module CheckerNarrowReferenceEffect.











Definition update(kind:NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.kind) index store old:=
 if is_zero(Store.acc 8902%num store)then
 if is_zero(Store.acc 9772%num store)then low 64 old else
 if ((NutProof.ReferenceNarrowRowEffect.ReferenceNarrowRowEffect.ready kind store) && (index==to_nat(Store.acc 15936%num store)))
 then low 64(NutProof.DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate kind(NutProof.ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc(NutProof.ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.address kind)store)(Store.acc 24316%num store)))else low 64 old
 else from_nat 64 0.
Theorem actual_next_lane(kind:NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.kind) {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)d:
 is_zero(Store.acc(NutProof.ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.guard kind)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 update kind(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)
 (Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active Member. rewrite(NutProof.ReferenceRFActiveEffect.ReferenceRFActiveEffect.actual_next d view Member).
 unfold NutProof.ReferenceRFActiveEffect.ReferenceRFActiveEffect.transition,update.
 case Reset:(is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 case Enabled:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 unfold NutProof.ReferenceRFActiveEffect.ReferenceRFActiveEffect.effect. rewrite(NutProof.ReferenceNarrowRowEffect.ReferenceNarrowRowEffect.actual_row_effect kind _ _ view Active)(NutProof.ReferenceNarrowLoadDataMasks.ReferenceNarrowLoadDataMasks.actual_response_leaf view kind). reflexivity.
Qed.
Print Assumptions actual_next_lane.
End CheckerNarrowReferenceEffect.
