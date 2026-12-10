From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTBitwiseDestinationControl DUTRVCBitwiseFunctionBindings DUTRVCBitwiseFunctionSelection DUTInstructionClassPriority DUTClassBitPatternTags.
Module DUTRVCBitwiseClass.
Definition class_tag (f:ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.family) := 5.
Lemma split_classes f : DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0=
 take(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected_index f)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0 ++
 (DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.guard(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected f),class_tag f)::
 drop(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected_index f).+1 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0.
Proof. destruct f;vm_compute;intro Ordinary;try discriminate;reflexivity. Qed.
Lemma prefix_guards f : DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 map fst(take(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected_index f)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0)=
 map DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.guard(take(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected_index f)DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.rows).
Proof. destruct f;vm_compute;intro Ordinary;try discriminate;reflexivity. Qed.
Theorem decoded_class {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.pattern(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 50658%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(class_tag f).
Proof.
 intros Ordinary Pattern.
 have Earlier:=DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.preceding_zero view f Ordinary Pattern.
 have Selected:=DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.pattern_selected view _ (DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected_member f Ordinary)Pattern.
 have Prefix:List.Forall(fun row:VarOrder.T*nat=>is_zero(Store.acc row.1(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected_index f)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0).
 { apply List.Forall_forall. intros row Member.
   have Mapped:=List.in_map fst _ _ Member.
   change(List.In row.1(map fst(take(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected_index f)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0))) in Mapped.
   rewrite(prefix_guards f Ordinary)in Mapped.
   apply List.in_map_iff in Mapped as [binding [Same BM]].
   have Zero:=proj1(List.Forall_forall _ _)Earlier binding BM. by rewrite Same in Zero. }
 rewrite(DUTInstructionClassPriority.DUTInstructionClassPriority.actual_decoded_class_0 view)(split_classes f Ordinary).
 have Active:is_zero(Store.acc(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.guard(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected f))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Selected.
 rewrite(DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.first_class _ (DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.guard(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected f),class_tag f) _ _ Prefix Active). reflexivity.
Qed.
Theorem actual_class {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.pattern(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 49965%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(if is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then class_tag f else 0).
Proof.
 intros Ordinary Pattern. have Head:=decoded_class view f Ordinary Pattern.
 have Actual:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view false.
 cbn[DUTClassBitPatternTags.DUTClassBitPatternTags.class_id]in Actual.
 rewrite Actual. unfold DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class.
 case Fault:(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 rewrite -(DUTClassBitPatternTags.DUTClassBitPatternTags.actual_decoded_class view false). exact Head.
Qed.
Print Assumptions decoded_class.
Print Assumptions actual_class.
End DUTRVCBitwiseClass.
