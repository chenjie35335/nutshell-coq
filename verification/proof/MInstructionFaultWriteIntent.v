From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTDecoderFaultWriteMask DUTBitwiseDestinationPorts DUTBitwiseDestinationTypes DUTDestinationControlBindings DUTRawRegisterIndexSemantics ADDRecordedWritebackFields EXWriteEnableHistory CSRCaptureFaultDefault CSRRegisterSourceKindRoute.
Module MInstructionFaultWriteIntent.



(* No instruction or FU restriction: the actual fault gate zeros both
   destination controls, even when the reference still decodes an M word. *)
Theorem capture_fault_destination {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 3343%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 3342%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5.
Proof.
 move=>Fault.
 have Mask:=DUTDecoderFaultWriteMask.DUTDecoderFaultWriteMask.fault_masks_write view false Fault.
 have All:=DUTDestinationControlBindings.DUTDestinationControlBindings.actual_equations choices phase previous inputs states view false.
 have N49905:=proj1(List.Forall_forall _ _)All _ (or_introl Logic.eq_refl).
 have N50256:=proj1(List.Forall_forall _ _)All _ (or_intror(or_introl Logic.eq_refl)).
 have N49904:=proj1(List.Forall_forall _ _)All _ (or_intror(or_intror(or_intror(or_introl Logic.eq_refl)))).
 have [_ A49905]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N49905 Logic.eq_refl.
 have [_ A50256]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N50256 Logic.eq_refl.
 have Ident:Store.acc 50256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 49905%num(ActualRegisterLane.ActualRegisterLane.lane_store view) by rewrite A50256 A49905.
 have Width:=DUTBitwiseDestinationTypes.DUTBitwiseDestinationTypes.actual_type5 view 49999%num(or_intror(or_introl Logic.eq_refl)).
 have Gate:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.zero_right_gate choices phase [::] _ _ 49904%num 50256%num 49999%num Width N49904.
 split;first exact(DUTDecoderFaultWriteMask.DUTDecoderFaultWriteMask.fault_masks_first_capture view Fault).
 rewrite(proj2(DUTBitwiseDestinationPorts.DUTBitwiseDestinationPorts.actual_ports view))Gate Ident Mask.
 reflexivity.
Qed.
(* This source is recovered from the retained owner's real packet history;
   fault-clear is deliberately not assumed. The implication describes the
   fault branch of that same capture, rather than an unrelated environment. *)
Theorem same_owner_fault_controls choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner issue:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 stores owner=Some issue ->
 exists enqueue source,
 enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 Store.acc 8378%num issue=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source) /\
 (is_zero(Store.acc 50659%num source)=false ->
  Store.acc 8332%num issue=zeros 5 /\
  Store.acc 8333%num issue=[::false] /\
  Store.acc 8336%num issue=from_nat 7 0 /\
  Store.acc 7963%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]).
Proof.
 move=>History Slot At.
 have[enqueue[source[Earlier[Capture[Word[RD[WEN[Function FU]]]]]]]]:=ADDRecordedWritebackFields.ADDRecordedWritebackFields.recorded_fields choices k states tokens stores History owner issue At.
 exists enqueue,source. split;first exact Earlier. split;first exact Capture. split;first exact Word.
 move=>Fault.
 destruct Capture as[o[i[s[origins[capture[Prefix[Same Event]]]]]]]. subst source.
 have[Enable Destination]:=capture_fault_destination capture Fault.
 rewrite Destination in RD. change(Store.acc 8332%num issue=zeros 5)in RD.
 rewrite Enable in WEN. change(Store.acc 8333%num issue=[::false])in WEN.
 rewrite(CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.fitted_input_function capture false)
 (CSRCaptureFaultDefault.CSRCaptureFaultDefault.actual_fault_default capture Fault)in Function.
 have EXWEN:=EXWriteEnableHistory.EXWriteEnableHistory.same_issue_history_write_enable choices k states tokens stores History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)owner Slot.
 rewrite At in EXWEN. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXWEN.
 rewrite WEN in EXWEN.
 exact(conj RD(conj WEN(conj Function EXWEN))).
Qed.
End MInstructionFaultWriteIntent.
