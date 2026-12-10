From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceBitwiseGuardExclusion CheckerCAndiCompletePacket.
Module ReferenceCAndiInstruction.
Definition row:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25830.
Lemma row_member : List.In row ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Proof. unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 44 right;left;reflexivity. Qed.
Theorem active_instruction {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc 25830%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 is_zero(Store.acc 41233%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=low 32(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intro Active. have Pattern:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern row view row_member Active.
 have Shape:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view.
 case Enabled:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Shape.
 - rewrite Shape in Pattern. discriminate Pattern.
 - case Original:(is_zero(Store.acc 41233%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Shape.
   + rewrite Shape in Pattern. discriminate Pattern.
   + exact(conj Enabled(conj Original Shape)).
Qed.
Theorem actual_pattern {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc 25830%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 andB(low 32(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))
 (DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.mask32(DUTCAndiControl.DUTCAndiControl.selected tt))=
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.literal32(DUTCAndiControl.DUTCAndiControl.selected tt).
Proof.
 intro Active. have Pattern:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern row view row_member Active.
 have[_[_ Word]]:=active_instruction view Active.
 rewrite Word(low_low _ (leqnn 32))in Pattern. exact Pattern.
Qed.
Theorem same_owner_destination choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) owner :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 is_zero(Store.acc 25830%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists issue_store enqueue source_store,
 stores owner=Some issue_store /\ enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source_store /\
 Store.acc 8332%num issue_store=(if is_zero(Store.acc 50659%num source_store)then DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7else zeros 5) /\
 Store.acc 8333%num issue_store=[::is_zero(Store.acc 50659%num source_store)] /\
 Store.acc 8336%num issue_store=(if is_zero(Store.acc 50659%num source_store)then from_nat 7(DUTCAndiControl.DUTCAndiControl.code tt)else from_nat 7 0) /\
 Store.acc 8337%num issue_store=(if is_zero(Store.acc 50659%num source_store)then from_nat 3 0 else from_nat 3 3).
Proof.
 intros Slot Active.
 exact(CheckerCAndiCompletePacket.CheckerCAndiCompletePacket.same_owner_destination choices k states tokens stores History view owner Slot(actual_pattern view Active)).
Qed.
Print Assumptions active_instruction.
Print Assumptions actual_pattern.
Print Assumptions same_owner_destination.
End ReferenceCAndiInstruction.
