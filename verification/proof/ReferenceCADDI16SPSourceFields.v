From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceCADDI4SPNSourceTypes ReferenceCADDI16SPGuardExclusion CRegisterAddReferenceExclusion ReferenceInstructionNormalization ReferenceRVCBitwiseSources ReferenceRFStandardSourceLeaves ReferenceRFIndexedRead ReferenceBitwiseImmediateI ImmediatePayloadNodeSemantics.
Module ReferenceCADDI16SPSourceFields.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma decoded_raw:
 is_zero(Store.acc 26351%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Active Valid.
 have Match:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26351 view ReferenceCADDI16SPGuardExclusion.ReferenceCADDI16SPGuardExclusion.selected_member(CRegisterAddReferenceExclusion.CRegisterAddReferenceExclusion.compare_active view ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26351 ReferenceCADDI16SPGuardExclusion.ReferenceCADDI16SPGuardExclusion.selected_member Active).
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view. cbn zeta in Decode. rewrite Valid in Decode.
 case Blocked:(ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode;last exact Decode.
 rewrite Decode in Match. vm_compute in Match. discriminate Match.
Qed.
Theorem stack_read:
 Store.acc 14779%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier 2)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 exact(ReferenceRFIndexedRead.ReferenceRFIndexedRead.bank_value(nth(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ReadPort 0%num[::]0%num)ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports 0)2 view ltac:(left;reflexivity)ltac:(do 2 right;left;reflexivity)).
Qed.
End Actual.
End ReferenceCADDI16SPSourceFields.
