From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceIMCSRGuardExclusion ReferenceBitwiseGuardExclusion DecoderMaskSelectedLow ReferenceMemoryInstructionView.
Module ReferenceIMMaskAlias.





Theorem selected_alias {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)source target:
 List.In source NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows ->List.In target NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows ->NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 source=NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 target ->NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 source=NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 target ->
 is_zero(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id source)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id target)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Source Target Mask Literal Active.
 have SM:=proj1(List.Forall_forall _ _)NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.members source Source.
 have TM:=proj1(List.Forall_forall _ _)NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.members target Target.
 have SI:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.identities Source.
 have TI:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.identities Target.
 move/eqP:SI=>SI. move/eqP:TI=>TI.
 have Match:=NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern source view SM ltac:(by rewrite SI).
 rewrite Mask Literal in Match.
 have[MB[MS[LB LS]]]:=proj1(List.Forall_forall _ _)NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.facts target TM.
 have Value:=DecoderMaskSelectedLow.DecoderMaskSelectedLow.guard_from_mask_low choices phase[::]_ _ (NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id target)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id target)14936%num 32(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_width target)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_bits target)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_width target)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_bits target)MB MS LB LS
 (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)
 (NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view target _ _ TM(or_introl Logic.eq_refl))
 (NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view target _ _ TM(or_intror(or_introl Logic.eq_refl)))Match.
 by rewrite TI in Value;rewrite Value.
Qed.
End ReferenceIMMaskAlias.
