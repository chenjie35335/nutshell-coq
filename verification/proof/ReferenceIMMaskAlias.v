From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceIMCSRGuardExclusion ReferenceBitwiseGuardExclusion DecoderMaskSelectedLow ReferenceMemoryInstructionView.
Module ReferenceIMMaskAlias.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module M:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Module G:=ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Theorem selected_alias {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)source target:
 List.In source G.im_rows ->List.In target G.im_rows ->M.mask32 source=M.mask32 target ->M.literal32 source=M.literal32 target ->
 is_zero(Store.acc(B.class_id source)(A.lane_store view))=false ->is_zero(Store.acc(B.class_id target)(A.lane_store view))=false.
Proof.
 move=>Source Target Mask Literal Active.
 have SM:=proj1(List.Forall_forall _ _)G.members source Source.
 have TM:=proj1(List.Forall_forall _ _)G.members target Target.
 have SI:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ G.identities Source.
 have TI:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ G.identities Target.
 move/eqP:SI=>SI. move/eqP:TI=>TI.
 have Match:=M.selected_pattern source view SM ltac:(by rewrite SI).
 rewrite Mask Literal in Match.
 have[MB[MS[LB LS]]]:=proj1(List.Forall_forall _ _)B.facts target TM.
 have Value:=DecoderMaskSelectedLow.DecoderMaskSelectedLow.guard_from_mask_low choices phase[::]_ _ (B.mask_id target)(B.guard_id target)14936%num 32(B.mask_width target)(B.mask_bits target)(B.literal_width target)(B.literal_bits target)MB MS LB LS
 (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)
 (B.node_equation view target _ _ TM(or_introl Logic.eq_refl))
 (B.node_equation view target _ _ TM(or_intror(or_introl Logic.eq_refl)))Match.
 by rewrite TI in Value;rewrite Value.
Qed.
End ReferenceIMMaskAlias.
