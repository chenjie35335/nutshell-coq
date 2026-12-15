From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceCLDGuardExclusion CompressedMemoryDecodeSelection ReferenceCADDI4SPNSourceTypes ReferenceCADDI4SPNGuardExclusion CRegisterAddReferenceExclusion ReferenceInstructionNormalization ReferenceRVCBitwiseSources ReferenceRFStandardSourceLeaves ReferenceRFIndexedRead ReferenceBitwiseImmediateI ImmediatePayloadNodeSemantics.
Module ReferenceCLDDestinationFields.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma selected_leaf:(Store.acc 27510%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27510%num 24543%num 4 2 (300,123) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 24543%num 24544%num 4 0 (300,122) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 24544%num 27523%num 6 0 (300,121) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27523%num 24545%num 9 0 (300,66) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 24545%num 24546%num 12 0 (300,65) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 24546%num 14936%num 15 0 (300,64) Logic.eq_refl Logic.eq_refl).
 rewrite -(@low_as_extract 5 _ (erefl true))-(@low_as_extract 7 _ (erefl true))-(@low_as_extract 10 _ (erefl true))-(@low_as_extract 13 _ (erefl true))-(@low_as_extract 16 _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 5 _ (erefl true))(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 7 _ (erefl true))(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 10 _ (erefl true))(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 13 _ (erefl true))(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 16 _ (erefl true)). reflexivity.
Qed.
Lemma prime_destination_field:is_zero(Store.acc 24204%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->(Store.acc 23659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=extract 4 2(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. have[Valid Decode]:=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.active_instruction view CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLD Active.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(301,15)23659%num 27505%num 3 Logic.eq_refl Logic.eq_refl(ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.type3 view 27505%num Logic.eq_refl)).
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(301,14)27505%num 27506%num 3 Logic.eq_refl Logic.eq_refl(ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.type3 view 27506%num Logic.eq_refl)Valid).
 have Z23511:is_zero(Store.acc 23511%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite(ReferenceCLDGuardExclusion.ReferenceCLDGuardExclusion.family_excludes view Active 23511%num ltac:(apply LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in;vm_compute;reflexivity)Logic.eq_refl). reflexivity. }
 rewrite(ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.mux3 view(301,13)27506%num 23511%num 24197%num 27507%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)Z23511.
 have Z23665:is_zero(Store.acc 23665%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite(ReferenceCLDGuardExclusion.ReferenceCLDGuardExclusion.family_excludes view Active 23665%num ltac:(apply LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in;vm_compute;reflexivity)Logic.eq_refl). reflexivity. }
 rewrite(ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.mux3 view(301,12)27507%num 23665%num 24197%num 27508%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)Z23665.
 rewrite(ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.mux3 view(301,11)27508%num 24204%num 27510%num 27509%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)Active.
 rewrite selected_leaf Decode !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 by rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 (extract 4 2(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(size_extract 4 2 _)).
Qed.
Theorem actual_destination:is_zero(Store.acc 24204%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->(Store.acc 24308%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=cat(extract 4 2(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(from_nat 2 1).
Proof.
 move=>Active. have Source:=prime_destination_field Active.
 have W:size(Store.acc 23659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 by rewrite Source size_extract.
 have[_ Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 24308%num (@Econst VarOrder.T(Fuint 2)[::true;false])(@Eref VarOrder.T 23659%num)2 3 _ _ Logic.eq_refl Logic.eq_refl Logic.eq_refl (ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.type3 view 23659%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Logic.eq_refl W(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(325,127)24308%num _ Logic.eq_refl Logic.eq_refl).
 by rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Source.
Qed.
End Actual.
End ReferenceCLDDestinationFields.
