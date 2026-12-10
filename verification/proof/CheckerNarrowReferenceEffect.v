From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualRegisterLane.
From NutProof Require ReferenceNarrowRowEffect ReferenceNarrowLoadDataShape ReferenceNarrowLoadDataMasks ReferenceNarrowLoadOperandSum DUTLoadFormatGuards DUTLoadNarrowFormatSelect ReferenceLDDataShape ReferenceRFActiveEffect.
Module CheckerNarrowReferenceEffect.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module E:=ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Module R:=ReferenceNarrowRowEffect.ReferenceNarrowRowEffect.
Module Shape:=ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.
Module Masks:=ReferenceNarrowLoadDataMasks.ReferenceNarrowLoadDataMasks.
Module NS:=ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.
Module K:=DUTLoadFormatGuards.DUTLoadFormatGuards.
Module N:=DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.
Module D:=ReferenceLDDataShape.ReferenceLDDataShape.
Definition update(kind:K.kind) index store old:=
 if is_zero(Store.acc 8902%num store)then
 if is_zero(Store.acc 9772%num store)then low 64 old else
 if ((R.ready kind store) && (index==to_nat(Store.acc 15936%num store)))
 then low 64(N.calculate kind(D.read_shift(Store.acc(Shape.address kind)store)(Store.acc 24316%num store)))else low 64 old
 else from_nat 64 0.
Theorem actual_next_lane(kind:K.kind) {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)d:
 is_zero(Store.acc(NS.guard kind)(A.lane_store view))=false ->
 List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(C.next_registers(V.view_state view))=
 update kind(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(A.lane_store view)
 (Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(A.lane_store view)).
Proof.
 move=>Active Member. rewrite(E.actual_next d view Member).
 unfold E.transition,update.
 case Reset:(is_zero(Store.acc 8902%num(A.lane_store view)));last reflexivity.
 case Enabled:(is_zero(Store.acc 9772%num(A.lane_store view)));first reflexivity.
 unfold E.effect. rewrite(R.actual_row_effect kind _ _ view Active)(Masks.actual_response_leaf view kind). reflexivity.
Qed.
Print Assumptions actual_next_lane.
End CheckerNarrowReferenceEffect.
