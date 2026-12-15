From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CControlCaptureDecode CControlImmediateSelection DUTDecodedInstructionSources DUTRawSourceKinds ReferenceRFStandardSourceLeaves.
Module CControlSourceKinds.
Lemma compressed_not_lui word:
 (extract 1 0 word != ones 2)=true ->(extract 6 0 word==from_nat 7 55)=false.
Proof.
 move=>Compressed. case Match:(extract 6 0 word==from_nat 7 55);last reflexivity.
 have Low:=f_equal (low 2)(elimT eqP Match).
 rewrite ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero (low_low _ (erefl true:2<=7)) in Low.
 have Low2:extract 1 0 word=ones 2.
 { rewrite ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero. exact Low. }
 by rewrite Low2 eqxx in Compressed.
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem class_tag op:
 CControlCaptureDecode.CControlCaptureDecode.O.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view)=CControlCaptureDecode.CControlCaptureDecode.class_code op.
Proof.
 move=>Pattern Clear. have[_[_ Class]]:=CControlCaptureDecode.CControlCaptureDecode.base_fields view op Pattern.
 have Actual:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_decoded_class view false.
 change(Store.acc 50658%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(DUTClassBitPatternTags.DUTClassBitPatternTags.decode false(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))) in Actual.
 rewrite Class in Actual. have Values:=f_equal to_nat Actual.
 have Bound:CControlCaptureDecode.CControlCaptureDecode.class_code op<2^4 by destruct op;reflexivity.
 rewrite (@to_nat_from_nat_bounded 4 _ Bound)(@to_nat_from_nat_bounded 4 _ (DUTDecodedInstructionSources.DUTDecodedInstructionSources.decoded_class_bound _)) in Values.
 rewrite /DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag /DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class Clear. symmetry. exact Values.
Qed.
Theorem jump_kinds:
 CControlCaptureDecode.CControlCaptureDecode.O.pattern CControlCaptureDecode.CControlCaptureDecode.O.CJ(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 3349%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\Store.acc 3348%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Pattern Clear. have Class:=class_tag CControlCaptureDecode.CControlCaptureDecode.O.CJ Pattern Clear.
 have Guard:CControlImmediateSelection.CControlImmediateSelection.pattern CControlImmediateSelection.CControlImmediateSelection.CJ(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { exact(RVCFamilyGuards.RVCFamilyGuards.guard_implies_class _ _ Pattern). }
 have Compressed:=CControlImmediateSelection.CControlImmediateSelection.compressed view CControlImmediateSelection.CControlImmediateSelection.CJ Guard.
 have NotLUI:DUTRawLUIFlag.DUTRawLUIFlag.is_lui false(ActualRegisterLane.ActualRegisterLane.lane_store view)=false.
 { apply compressed_not_lui. exact Compressed. }
 have[Left Right]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds view false.
 rewrite /DUTRawSourceKinds.DUTRawSourceKinds.kind1 NotLUI Class in Left.
 rewrite /DUTRawSourceKinds.DUTRawSourceKinds.kind2 Class in Right.
 exact(conj Left Right).
Qed.
End Actual.
End CControlSourceKinds.
