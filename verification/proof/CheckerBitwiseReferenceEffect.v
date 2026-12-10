From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceBitwiseEffectSelection ReferenceRFBitwiseData ReferenceRFActiveEffect.
Module CheckerBitwiseReferenceEffect.
Lemma selected_data f : ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.ordinary f=true ->
 ReferenceBitwiseEffectSelection.ReferenceBitwiseEffectSelection.selected_data f=ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.out f.
Proof. destruct f;cbn[ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.ordinary];intro H;try discriminate H;reflexivity. Qed.
Definition value f store:=low 64(ReferenceRFBitwiseData.ReferenceRFBitwiseData.expression f store).
Definition update f index store old:=
 if is_zero(Store.acc(8902%num)store) then
 if index==to_nat(Store.acc(15936%num)store)then value f store else low 64 old
 else from_nat 64 0.
Lemma owned_effect f index owner old {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.ordinary f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 ReferenceRFActiveEffect.ReferenceRFActiveEffect.owned_transition index(ActualRegisterLane.ActualRegisterLane.lane_store view)(Some owner)old=
 update f index(ActualRegisterLane.ActualRegisterLane.lane_store view)old.
Proof.
 intros Ordinary Active.
 unfold ReferenceRFActiveEffect.ReferenceRFActiveEffect.owned_transition,update.
 case Reset:(is_zero(Store.acc(8902%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 unfold ReferenceRFActiveEffect.ReferenceRFActiveEffect.effect.
 rewrite(ReferenceBitwiseEffectSelection.ReferenceBitwiseEffectSelection.actual_row_effect f _ old view Ordinary Active)(selected_data f Ordinary)(ReferenceRFBitwiseData.ReferenceRFBitwiseData.actual_data f view).
 reflexivity.
Qed.
Theorem same_owner_reference_effect choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 previous inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner f :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.ordinary f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists issue_store,
 stores owner=Some issue_store /\ Nat.lt owner k /\
 Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.checker_word(Store.acc(8378%num)issue_store) /\
 forall d,List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 update f(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Slot Ordinary Active.
 have [Lanes Owner]:=ReferenceRFActiveEffect.ReferenceRFActiveEffect.checker_owned_effect choices k states tokens stores History previous inputs view.
 have [issue_store [At [Before Instruction]]]:=Owner owner Slot.
 exists issue_store. split;first exact At. split;first exact Before. split;first exact Instruction.
 intros d Member. rewrite(Lanes d Member)Slot. exact(owned_effect f _ owner _ view Ordinary Active).
Qed.
Print Assumptions owned_effect.
Print Assumptions same_owner_reference_effect.
End CheckerBitwiseReferenceEffect.
