From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceCLWRowEffect ReferenceCLDRowEffect ReferenceCLWSPRowEffect ReferenceCLDSPRowEffect ReferenceCompressedLoadDataShape ReferenceRFActiveEffect.
Module CheckerCompressedLoadReferenceEffect.
Definition destination op:=match op with CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLW=>27269%num|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLD=>24308%num|_=>15936%num end.
Definition update op index store old:=
 if is_zero(Store.acc 8902%num store)then
 if is_zero(Store.acc 9772%num store)then low 64 old else
 if index==to_nat(Store.acc(destination op)store)
 then low 64(Store.acc(ReferenceCompressedLoadDataShape.ReferenceCompressedLoadDataShape.leaf op)store)else low 64 old
 else from_nat 64 0.
Theorem actual_next_lane{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op d:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=false ->
 is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 update op(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Load Active Member. rewrite(ReferenceRFActiveEffect.ReferenceRFActiveEffect.actual_next d view Member).
 unfold ReferenceRFActiveEffect.ReferenceRFActiveEffect.transition,update.
 case Reset:(is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 case Enabled:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 unfold ReferenceRFActiveEffect.ReferenceRFActiveEffect.effect.
 destruct op;try discriminate Load.
 - by rewrite(ReferenceCLWRowEffect.ReferenceCLWRowEffect.actual_row_effect _ _ view Active).
 - by rewrite(ReferenceCLDRowEffect.ReferenceCLDRowEffect.actual_row_effect _ _ view Active).
 - by rewrite(ReferenceCLWSPRowEffect.ReferenceCLWSPRowEffect.actual_row_effect _ _ view Active).
 - by rewrite(ReferenceCLDSPRowEffect.ReferenceCLDSPRowEffect.actual_row_effect _ _ view Active).
Qed.
End CheckerCompressedLoadReferenceEffect.
