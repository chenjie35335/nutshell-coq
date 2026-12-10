From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceCSRRowEffect CSRRegisterSourceKindDecode ReferenceRFActiveEffect.
Module CheckerCSRReferenceEffect.
Definition update op index store old:=
 if is_zero(Store.acc 8902%num store)then
 if ReferenceCSRRowEffect.ReferenceCSRRowEffect.enabled op store &&(index==to_nat(Store.acc 15936%num store))
 then low 64(Store.acc(ReferenceCSRRowEffect.ReferenceCSRRowEffect.selected_data op)store)else low 64 old
 else from_nat 64 0.
Lemma owned_effect op index owner old {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 ReferenceRFActiveEffect.ReferenceRFActiveEffect.owned_transition index(ActualRegisterLane.ActualRegisterLane.lane_store view)(Some owner)old=
 update op index(ActualRegisterLane.ActualRegisterLane.lane_store view)old.
Proof.
 move=>Class Pattern. unfold ReferenceRFActiveEffect.ReferenceRFActiveEffect.owned_transition,update.
 case Reset:(is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 unfold ReferenceRFActiveEffect.ReferenceRFActiveEffect.effect.
 rewrite(ReferenceCSRRowEffect.ReferenceCSRRowEffect.actual_row_effect op _ old view Class Pattern). reflexivity.
Qed.
Theorem same_owner_reference_effect choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 previous inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner op :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 exists issue_store,
 stores owner=Some issue_store /\ Nat.lt owner k /\
 Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.checker_word(Store.acc(8378%num)issue_store) /\
 forall d,List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 update op(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(ActualRegisterLane.ActualRegisterLane.lane_store view)
 (Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Slot Class Pattern.
 have [Lanes Owner]:=ReferenceRFActiveEffect.ReferenceRFActiveEffect.checker_owned_effect choices k states tokens stores History previous inputs view.
 have [issue_store [At [Before Instruction]]]:=Owner owner Slot.
 exists issue_store. split;first exact At. split;first exact Before. split;first exact Instruction.
 intros d Member. rewrite(Lanes d Member)Slot. exact(owned_effect op _ owner _ view Class Pattern).
Qed.
Print Assumptions same_owner_reference_effect.
End CheckerCSRReferenceEffect.
