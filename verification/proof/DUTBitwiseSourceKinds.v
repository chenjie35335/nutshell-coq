From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTBitwiseDestinationControl DUTRawSourceKinds.
Module DUTBitwiseSourceKinds.
Definition immediate f := match f with
 ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 | ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 | ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 => true | _=>false end.
Lemma class_flags f : ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 SourceKindTableSemantics.SourceKindTableSemantics.pc_source(DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.class_tag f)=false /\
 SourceKindTableSemantics.SourceKindTableSemantics.immediate_source(DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.class_tag f)=immediate f.
Proof. destruct f;cbn;intros;try discriminate;split;reflexivity. Qed.
Lemma actual_tag {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)f :
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.pattern(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 (if is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))then DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.class_tag f else 0).
Proof.
 intros Ordinary Pattern.
 have Class:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.actual_class_tag view false.
 change(to_nat(Store.acc(49965%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view))in Class.
 rewrite (DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.actual_class view f Ordinary Pattern)in Class.
 have Bound:(if is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))then DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.class_tag f else 0)<16.
 { destruct(is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))),f;reflexivity. }
 rewrite (@to_nat_from_nat_bounded 4 _ Bound)in Class. symmetry. exact Class.
Qed.
Theorem normal_source_kinds {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)f :
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.pattern(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 is_zero(Store.acc(50659%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 SourceKindTableSemantics.SourceKindTableSemantics.pc_source(DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 SourceKindTableSemantics.SourceKindTableSemantics.immediate_source(DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view))=immediate f /\
 Store.acc(3349%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc(3348%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::immediate f].
Proof.
 intros Ordinary Pattern Normal.
 have Tag:=actual_tag view f Ordinary Pattern. rewrite Normal in Tag.
 have [PC Imm]:=class_flags f Ordinary.
 have [Left Right]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds view false.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind1 in Left.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind2 in Right.
 rewrite Tag PC andbF in Left. rewrite Tag Imm in Right.
 split;first by rewrite Tag PC. split;first by rewrite Tag Imm.
 exact(conj Left Right).
Qed.
Print Assumptions actual_tag.
Print Assumptions normal_source_kinds.
End DUTBitwiseSourceKinds.
