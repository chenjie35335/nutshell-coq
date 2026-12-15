From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceFrontendIMReturnExclusion ReferenceFrontendIMCLegalCSRChoice DecoderMaskDisjoint FrontendIMCLegalInstructionDomain ReferenceIMReturnGuardBindings ReferenceMemoryInstructionView ReferenceBitwiseGuardExclusion DecoderMaskSemantics DecoderMaskProjection MisaNonCSRReferenceStep MisaReferenceActualChoice ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module ReferenceFrontendIMCLegalReturnExclusion.
Lemma return_low_certificate:
 all(fun r=>(low 2(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r)==ones 2) &&
 (low 2(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r)==ones 2))ReferenceIMReturnGuardBindings.ReferenceIMReturnGuardBindings.csr_rows=true.
Proof. vm_compute;reflexivity. Qed.
Theorem mask_false word r:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word word ->List.In r ReferenceIMReturnGuardBindings.ReferenceIMReturnGuardBindings.csr_rows ->
 (ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r==andB(low 32 word)(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r))=false.
Proof.
 move=>[IM|Compressed] Member.
 - exact(ReferenceFrontendIMReturnExclusion.ReferenceFrontendIMReturnExclusion.mask_false word r IM Member).
 - have Different:=FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_word_low_two word Compressed.
   have Cert:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ return_low_certificate Member.
   move/andP:Cert=>[/eqP Mask /eqP Literal].
   case Compare:(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r==andB(low 32 word)(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r));last reflexivity.
   move/eqP:Compare=>Match. have Low:=f_equal(low 2)Match.
   rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB Mask Literal(low_low _ (Logic.eq_refl true:2<=32))in Low.
   have One:=andB1(low 2 word). rewrite size_low in One.
   rewrite One in Low. by rewrite -Low eqxx in Different.
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma decoded_csr_false r:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->List.In r ReferenceIMReturnGuardBindings.ReferenceIMReturnGuardBindings.csr_rows ->
 Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>IM CSR.
 have Member:=proj1(List.Forall_forall _ _)ReferenceIMReturnGuardBindings.ReferenceIMReturnGuardBindings.csr_members r CSR.
 have Identity:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceIMReturnGuardBindings.ReferenceIMReturnGuardBindings.csr_identities CSR.
 move/eqP:Identity=>Identity.
 have[MB[MS[LB LS]]]:=proj1(List.Forall_forall _ _)ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.facts r Member.
 have[MT MV]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node choices phase[::]_ _ (ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)14936%num 32(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_width r)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_bits r)MB MS
 (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view r _ _ Member(or_introl Logic.eq_refl)).
 have Size:size(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 32 by rewrite MV ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Compare:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase[::]_ _ (ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)32(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_width r)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_bits r)LB LS Size MT(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view r _ _ Member(or_intror(or_introl Logic.eq_refl))).
 have[_[_[MaskLow _]]]:=proj1(List.Forall_forall _ _)ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.padded r Member.
 change(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(andB(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r)))in MV.
 have MaskValue:Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r).
 { by rewrite MV ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB MaskLow. }
 change(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r==Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)])in Compare.
 rewrite MaskValue(mask_false _ r IM CSR)Identity in Compare. exact Compare.
Qed.
Theorem no_returns:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 20870%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\is_zero(Store.acc 21070%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>IM Valid.
 have Decoded:=ReferenceFrontendIMCLegalCSRChoice.ReferenceFrontendIMCLegalCSRChoice.decoded_imc view IM Valid.
 have Ret0:=decoded_csr_false ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870 Decoded ltac:(cbn[ReferenceIMReturnGuardBindings.ReferenceIMReturnGuardBindings.csr_rows List.In];tauto).
 have Ret1:=decoded_csr_false ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070 Decoded ltac:(cbn[ReferenceIMReturnGuardBindings.ReferenceIMReturnGuardBindings.csr_rows List.In];tauto).
 cbn[ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id]in Ret0,Ret1. rewrite Ret0 Ret1. split;reflexivity.
Qed.
End Actual.
End ReferenceFrontendIMCLegalReturnExclusion.
