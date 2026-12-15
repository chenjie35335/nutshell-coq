From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceCLWGuardExclusion CompressedMemoryDecodeSelection ReferenceCADDI4SPNSourceTypes ReferenceCADDI4SPNGuardExclusion CRegisterAddReferenceExclusion ReferenceInstructionNormalization ReferenceRVCBitwiseSources ReferenceRFStandardSourceLeaves ReferenceRFIndexedRead ReferenceBitwiseImmediateI ImmediatePayloadNodeSemantics.
Module ReferenceCLWDestinationFields.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma selected_leaf:(Store.acc 27522%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=extract 4 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27522%num 27555%num 4 2 (300,52) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27555%num 27556%num 4 0 (300,51) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27556%num 27557%num 6 0 (300,49) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27557%num 27558%num 9 0 (300,47) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27558%num 27559%num 12 0 (300,45) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27559%num 14936%num 15 0 (300,43) Logic.eq_refl Logic.eq_refl).
 rewrite -(@low_as_extract 5 _ (erefl true))-(@low_as_extract 7 _ (erefl true))-(@low_as_extract 10 _ (erefl true))-(@low_as_extract 13 _ (erefl true))-(@low_as_extract 16 _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 5 _ (erefl true))(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 7 _ (erefl true))(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 10 _ (erefl true))(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 13 _ (erefl true))(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 4 2 16 _ (erefl true)). reflexivity.
Qed.
Lemma prime_destination_field:is_zero(Store.acc 27167%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->(Store.acc 23659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=extract 4 2(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. have[Valid Decode]:=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.active_instruction view CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLW Active.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(301,15)23659%num 27505%num 3 Logic.eq_refl Logic.eq_refl(ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.type3 view 27505%num Logic.eq_refl)).
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(301,14)27505%num 27506%num 3 Logic.eq_refl Logic.eq_refl(ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.type3 view 27506%num Logic.eq_refl)Valid).
 have Z23511:is_zero(Store.acc 23511%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite(ReferenceCLWGuardExclusion.ReferenceCLWGuardExclusion.family_excludes view Active 23511%num ltac:(apply LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in;vm_compute;reflexivity)Logic.eq_refl). reflexivity. }
 rewrite(ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.mux3 view(301,13)27506%num 23511%num 24197%num 27507%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)Z23511.
 have Z23665:is_zero(Store.acc 23665%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite(ReferenceCLWGuardExclusion.ReferenceCLWGuardExclusion.family_excludes view Active 23665%num ltac:(apply LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in;vm_compute;reflexivity)Logic.eq_refl). reflexivity. }
 rewrite(ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.mux3 view(301,12)27507%num 23665%num 24197%num 27508%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)Z23665.
 have Z24204:is_zero(Store.acc 24204%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite(ReferenceCLWGuardExclusion.ReferenceCLWGuardExclusion.family_excludes view Active 24204%num ltac:(apply LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in;vm_compute;reflexivity)Logic.eq_refl). reflexivity. }
 rewrite(ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.mux3 view(301,11)27508%num 24204%num 27510%num 27509%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)Z24204.
 have Z25100:is_zero(Store.acc 25100%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite(ReferenceCLWGuardExclusion.ReferenceCLWGuardExclusion.family_excludes view Active 25100%num ltac:(apply LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in;vm_compute;reflexivity)Logic.eq_refl). reflexivity. }
 rewrite(ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.mux3 view(301,10)27509%num 25100%num 24197%num 27511%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)Z25100.
 have Z25246:is_zero(Store.acc 25246%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite(ReferenceCLWGuardExclusion.ReferenceCLWGuardExclusion.family_excludes view Active 25246%num ltac:(apply LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in;vm_compute;reflexivity)Logic.eq_refl). reflexivity. }
 rewrite(ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.mux3 view(301,9)27511%num 25246%num 24197%num 27512%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)Z25246.
 have Z25391:is_zero(Store.acc 25391%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite(ReferenceCLWGuardExclusion.ReferenceCLWGuardExclusion.family_excludes view Active 25391%num ltac:(apply LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in;vm_compute;reflexivity)Logic.eq_refl). reflexivity. }
 rewrite(ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.mux3 view(301,8)27512%num 25391%num 24197%num 27513%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)Z25391.
 have Z25536:is_zero(Store.acc 25536%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite(ReferenceCLWGuardExclusion.ReferenceCLWGuardExclusion.family_excludes view Active 25536%num ltac:(apply LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in;vm_compute;reflexivity)Logic.eq_refl). reflexivity. }
 rewrite(ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.mux3 view(301,7)27513%num 25536%num 24197%num 27514%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)Z25536.
 have Z25830:is_zero(Store.acc 25830%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite(ReferenceCLWGuardExclusion.ReferenceCLWGuardExclusion.family_excludes view Active 25830%num ltac:(apply LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in;vm_compute;reflexivity)Logic.eq_refl). reflexivity. }
 rewrite(ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.mux3 view(301,6)27514%num 25830%num 24197%num 27515%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)Z25830.
 have Z25944:is_zero(Store.acc 25944%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite(ReferenceCLWGuardExclusion.ReferenceCLWGuardExclusion.family_excludes view Active 25944%num ltac:(apply LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in;vm_compute;reflexivity)Logic.eq_refl). reflexivity. }
 rewrite(ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.mux3 view(301,5)27515%num 25944%num 24197%num 27516%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)Z25944.
 have Z26061:is_zero(Store.acc 26061%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite(ReferenceCLWGuardExclusion.ReferenceCLWGuardExclusion.family_excludes view Active 26061%num ltac:(apply LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in;vm_compute;reflexivity)Logic.eq_refl). reflexivity. }
 rewrite(ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.mux3 view(301,4)27516%num 26061%num 24197%num 27517%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)Z26061.
 have Z26257:is_zero(Store.acc 26257%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite(ReferenceCLWGuardExclusion.ReferenceCLWGuardExclusion.family_excludes view Active 26257%num ltac:(apply LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in;vm_compute;reflexivity)Logic.eq_refl). reflexivity. }
 rewrite(ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.mux3 view(301,3)27517%num 26257%num 27519%num 27518%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)Z26257.
 have Z26682:is_zero(Store.acc 26682%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite(ReferenceCLWGuardExclusion.ReferenceCLWGuardExclusion.family_excludes view Active 26682%num ltac:(apply LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in;vm_compute;reflexivity)Logic.eq_refl). reflexivity. }
 rewrite(ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.mux3 view(301,2)27518%num 26682%num 24197%num 27520%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)Z26682.
 have Z26736:is_zero(Store.acc 26736%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite(ReferenceCLWGuardExclusion.ReferenceCLWGuardExclusion.family_excludes view Active 26736%num ltac:(apply LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in;vm_compute;reflexivity)Logic.eq_refl). reflexivity. }
 rewrite(ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.mux3 view(301,1)27520%num 26736%num 24197%num 27521%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)Z26736.
 have V27521:Store.acc 27521%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 27522%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(301,0)27521%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
   have LeafType:=ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.type3 view 27522%num Logic.eq_refl.
   cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LeafType maxnn in Value.
   rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
   rewrite LeafType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Nat.max_id Active subnn zext0 in Value. exact Value. }
 rewrite V27521.
 rewrite selected_leaf Decode !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 by rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 (extract 4 2(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(size_extract 4 2 _)).
Qed.
Theorem actual_destination:is_zero(Store.acc 27167%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->(Store.acc 27269%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=cat(extract 4 2(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(from_nat 2 1).
Proof.
 move=>Active. have Source:=prime_destination_field Active.
 have W:size(Store.acc 23659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=3 by rewrite Source size_extract.
 have[_ Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::]_ _ 27269%num (@Econst VarOrder.T(Fuint 2)[::true;false])(@Eref VarOrder.T 23659%num)2 3 _ _ Logic.eq_refl Logic.eq_refl Logic.eq_refl (ReferenceCADDI4SPNSourceTypes.ReferenceCADDI4SPNSourceTypes.type3 view 23659%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Logic.eq_refl W(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(301,16)27269%num _ Logic.eq_refl Logic.eq_refl).
 by rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Source.
Qed.
End Actual.
End ReferenceCLWDestinationFields.
