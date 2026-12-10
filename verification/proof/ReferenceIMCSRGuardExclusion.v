From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import TypeFlowCertificates LoExpressionFacts.
From NutProof Require ReferenceBitwiseGuardExclusionBindings ReferenceBitwiseGuardExclusionTypes DecoderMaskSelectedLow DecoderMaskDisjoint DecoderMaskSemantics DecoderMaskProjection UIntForwardingFacts.
From NutProof Require ReferenceBitwiseGuardExclusion MisaNonCSRReferenceStep MisaReferenceActualChoice.
Module ReferenceIMCSRGuardExclusion.
Import ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module N:=MisaNonCSRReferenceStep.MisaNonCSRReferenceStep.
Module S:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Definition im_rows:seq mask_row:=[::row_33445;row_33522;row_33599;row_34278;row_34352;row_34426;row_22386;row_22472;row_22568;row_22654;row_22754;row_22838;row_22919;row_23013;row_23094;row_23191;row_23269;row_23352;row_23433;row_28098;row_28347;row_28704;row_29060;row_29145;row_29230;row_29314;row_29398;row_29483;row_29563;row_29641;row_29719;row_29801;row_29881;row_29962;row_30039;row_30114;row_30189;row_30269;row_30276;row_30289;row_30298;row_30547;row_30795;row_31021;row_31377;row_31682;row_32041;row_32400;row_32743;row_32768;row_32793;row_32818;row_32843;row_32868;row_32893;row_33018;row_33131;row_33211;row_33289;row_33367;row_33676;row_33754;row_33834;row_33911;row_33982;row_34051;row_34128;row_34203;row_34500;row_34575;row_34651].
Definition csr_rows:seq mask_row:=[::row_19917;row_18992;row_18066;row_17133;row_16207;row_15276].
Lemma members:List.Forall(fun r=>List.In r all_rows)im_rows.
Proof. unfold im_rows;repeat(apply List.Forall_cons;[cbn[all_rows List.In];tauto|]);constructor. Qed.
Lemma csr_members:List.Forall(fun r=>List.In r all_rows)csr_rows.
Proof. unfold csr_rows;repeat(apply List.Forall_cons;[cbn[all_rows List.In];tauto|]);constructor. Qed.
Lemma identities:all(fun r=>guard_id r==class_id r)im_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma csr_identities:all(fun r=>guard_id r==class_id r)csr_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma disjoint:all(fun selected=>all(fun r=>andB(literal32 selected)(mask32 r)!=andB(literal32 r)(mask32 selected))csr_rows)im_rows=true.
Proof. vm_compute;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma csr_compare_false selected r:
 List.In selected im_rows ->List.In r csr_rows ->
 is_zero(Store.acc(class_id selected)(A.lane_store view))=false ->
 Store.acc(class_id r)(A.lane_store view)=[::false].
Proof.
 move=>IM CSR Active.
 have SelectedMember:=proj1(List.Forall_forall _ _)members selected IM.
 have Member:=proj1(List.Forall_forall _ _)csr_members r CSR.
 have Identity:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ identities IM.
 have CSRIdentity:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ csr_identities CSR.
 move/eqP:Identity=>Identity. move/eqP:CSRIdentity=>CSRIdentity.
 have Selected:=selected_pattern selected view SelectedMember ltac:(by rewrite Identity).
 have CrossTable:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ disjoint IM.
 have CrossDifferent:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CrossTable CSR.
 have [MB [MS [LB LS]]]:=proj1(List.Forall_forall _ _) facts r Member.
 have [MT MV]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node choices phase [::] _ _ (mask_id r)(14936%num)32(mask_width r)(mask_bits r)MB MS
 (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)(node_equation view r _ _ Member (or_introl Logic.eq_refl)).
 have Size:size(Store.acc(mask_id r)(A.lane_store view))=32 by rewrite MV ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Compare:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase [::] _ _ (guard_id r)(mask_id r)32(literal_width r)(literal_bits r)LB LS Size MT(node_equation view r _ _ Member(or_intror(or_introl Logic.eq_refl))).
 case Match:(zext(32-literal_width r)(literal_bits r)==Store.acc(mask_id r)(A.lane_store view))in Compare.
 - have Other:=selected_pattern r view Member ltac:(by rewrite Compare).
   have[W1 _]:=proj1(List.Forall_forall _ _)padded selected SelectedMember.
   have[W2 _]:=proj1(List.Forall_forall _ _)padded r Member.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32(Store.acc 14936%num(A.lane_store view)))(mask32 selected)(mask32 r)(size_low _ _)W1 W2.
   rewrite Selected Other in Cross. by rewrite Cross eqxx in CrossDifferent.
 - by rewrite CSRIdentity in Compare.
Qed.
Theorem selected_im_no_csr selected:List.In selected im_rows ->
 is_zero(Store.acc(class_id selected)(A.lane_store view))=false ->N.no_csr_instruction(A.lane_store view).
Proof.
 move=>IM Active. unfold N.no_csr_instruction.
 have H0:=csr_compare_false selected row_19917 IM ltac:(cbn[csr_rows List.In];tauto)Active.
 have H1:=csr_compare_false selected row_18992 IM ltac:(cbn[csr_rows List.In];tauto)Active.
 have H2:=csr_compare_false selected row_18066 IM ltac:(cbn[csr_rows List.In];tauto)Active.
 have H3:=csr_compare_false selected row_17133 IM ltac:(cbn[csr_rows List.In];tauto)Active.
 have H4:=csr_compare_false selected row_16207 IM ltac:(cbn[csr_rows List.In];tauto)Active.
 have H5:=csr_compare_false selected row_15276 IM ltac:(cbn[csr_rows List.In];tauto)Active.
 cbn[class_id]in H0,H1,H2,H3,H4,H5.
 rewrite H0 H1 H2 H3 H4 H5. repeat split;reflexivity.
Qed.
Definition im_or_idle:=is_zero(Store.acc 9772%num(A.lane_store view))=true \/
 exists selected,List.In selected im_rows /\ is_zero(Store.acc(class_id selected)(A.lane_store view))=false.
Theorem actual_no_choice:im_or_idle ->S.choice_10205(A.lane_store view)=None.
Proof.
 move=>[Idle|[selected[Member Active]]].
 - by rewrite /S.choice_10205 /S.choice_14580 Idle.
 - exact(N.no_choice _(selected_im_no_csr selected Member Active)).
Qed.
End Actual.
Print Assumptions actual_no_choice.
End ReferenceIMCSRGuardExclusion.
