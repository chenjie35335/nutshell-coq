From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTBitwiseFunctionBindings DUTBitwiseFunctionSelection DUTInstructionClassPriority DUTClassBitPatternTags.
Module DUTBitwiseDestinationControl.
Definition class_tag f := match f with
 ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F0|ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F1|ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F2=>5 | _=>4 end.
Lemma first_class prefix chosen suffix store :
 List.Forall(fun row:VarOrder.T*nat=>is_zero(Store.acc row.1 store)=true)prefix ->
 is_zero(Store.acc chosen.1 store)=false ->
 DUTInstructionClassPriority.DUTInstructionClassPriority.priority(prefix++chosen::suffix)store=chosen.2.
Proof.
 intro Earlier. induction Earlier as [|r rest Zero Rest IH];intro Active.
 - change((if is_zero(Store.acc chosen.1 store) then DUTInstructionClassPriority.DUTInstructionClassPriority.priority suffix store else chosen.2)=chosen.2). by rewrite Active.
 - change((if is_zero(Store.acc r.1 store) then DUTInstructionClassPriority.DUTInstructionClassPriority.priority(rest++chosen::suffix)store else r.2)=chosen.2).
   rewrite Zero. exact(IH Active).
Qed.
Lemma split_classes f : ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0=
 take(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected_index f)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0 ++
 (DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.guard(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected f),class_tag f)::
 drop(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected_index f).+1 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0.
Proof. destruct f;vm_compute;intro Ordinary;try discriminate;reflexivity. Qed.
Lemma prefix_guards f : ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 map fst(take(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected_index f)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0)=
 map DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.guard(take(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected_index f)DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.rows).
Proof. destruct f;vm_compute;intro Ordinary;try discriminate;reflexivity. Qed.
Theorem decoded_class {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.pattern(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 50658%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(class_tag f).
Proof.
 intros Ordinary Pattern.
 have Earlier:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.preceding_zero view f Ordinary Pattern.
 have Selected:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.pattern_selected view _ (DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected_member f Ordinary)Pattern.
 have Prefix:List.Forall(fun row:VarOrder.T*nat=>is_zero(Store.acc row.1(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected_index f)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0).
 { apply List.Forall_forall. intros row Member.
   have Mapped:=List.in_map fst _ _ Member.
   change(List.In row.1(map fst(take(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected_index f)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0))) in Mapped.
   rewrite(prefix_guards f Ordinary)in Mapped.
   apply List.in_map_iff in Mapped as [binding [Same BM]].
   have Zero:=proj1(List.Forall_forall _ _)Earlier binding BM. by rewrite Same in Zero. }
 rewrite(DUTInstructionClassPriority.DUTInstructionClassPriority.actual_decoded_class_0 view)(split_classes f Ordinary).
 have Active:is_zero(Store.acc(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.guard(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected f))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Selected.
 rewrite(first_class _ (DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.guard(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected f),class_tag f) _ _ Prefix Active). reflexivity.
Qed.
Theorem actual_class {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.pattern(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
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
End DUTBitwiseDestinationControl.
