From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CompressedLDDecodeSelection ReferenceCAndiSources ReferenceRVCBitwiseSources ReferenceRFStandardSourceLeaves ReferenceBitwiseImmediateI ReferenceImmediateMuxSemantics ReferenceRFIndexedRead ReferenceRFIndexedReadBindings ParameterizedRFTransitionCone LoExpressionFacts.
Module ReferenceCompressedLDReadFields.








Definition cld_port:=nth(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ReadPort 0%num[::]0%num)ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports 19.
Lemma port_member:List.In cld_port ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports.
Proof. do 19 right;left;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma base_prime_field:
 is_zero(Store.acc 24204%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 27525%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have V27530:=ReferenceCAndiSources.ReferenceCAndiSources.mux3 view(300,115)27530%num 24204%num 27533%num 27532%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite Active ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.leaf_27533(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27530.
 have V27528:=ReferenceCAndiSources.ReferenceCAndiSources.mux3 view(300,116)27528%num 23905%num 27531%num 27530%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.leaf_27531 V27530 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27528.
 have V27526:=ReferenceCAndiSources.ReferenceCAndiSources.mux3 view(300,117)27526%num 23665%num 27529%num 27528%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.leaf_27529 V27528 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27526.
 have V27525:=ReferenceCAndiSources.ReferenceCAndiSources.mux3 view(300,118)27525%num 23511%num 27527%num 27526%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.leaf_27527 V27526 if_same(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _)in V27525. exact V27525.
Qed.
Theorem cld_prime_field:
 is_zero(Store.acc 24204%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 24197%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. have[Valid Decode]:=CompressedLDDecodeSelection.CompressedLDDecodeSelection.active_instruction view CompressedLDDecodeSelection.CompressedLDDecodeSelection.CLD Active.
 have Base:=base_prime_field Active.
 have Gate:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(300,119)27524%num 27525%num 3 Logic.eq_refl Logic.eq_refl(ReferenceCAndiSources.ReferenceCAndiSources.type3 view 27525%num Logic.eq_refl)Valid.
 have Alias:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(300,120)24197%num 27524%num 3 Logic.eq_refl Logic.eq_refl(ReferenceCAndiSources.ReferenceCAndiSources.type3 view 27524%num Logic.eq_refl).
 by rewrite Alias Gate Base Decode !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _).
Qed.
Theorem cld_index:
 is_zero(Store.acc 24204%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 24512%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=cat(extract 9 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(from_nat 2 1).
Proof.
 move=>Active.
 have N:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(326,0)24512%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite(ReferenceCAndiSources.ReferenceCAndiSources.type3 view 24197%num Logic.eq_refl)in Value.
 change(Store.acc 24512%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(cat(Store.acc 24197%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 2 1)))in Value.
 rewrite Value(cld_prime_field Active). apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_cat size_from_nat size_extract.
Qed.
Theorem cld_read:
 is_zero(Store.acc 24204%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 24510%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(cat(extract 9 7(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(from_nat 2 1))))(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. have Read:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read cld_port view port_member.
 change(Store.acc 24510%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 24512%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Read.
 by rewrite(cld_index Active)in Read.
Qed.
(* The real stack register read has no rd!=0 premise. Reserved destination
   legality belongs to original frontend support, not to the SP read path. *)
Theorem cldsp_read:
 Store.acc 14779%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier 2)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 exact(ReferenceRFIndexedRead.ReferenceRFIndexedRead.bank_value cld_port 2 view port_member ltac:(cbn[ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.indices iota List.In];tauto)).
Qed.
End Actual.
Print Assumptions cld_read.
Print Assumptions cldsp_read.
End ReferenceCompressedLDReadFields.
