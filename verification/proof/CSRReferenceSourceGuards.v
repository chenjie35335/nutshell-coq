From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ReferenceCSRNop ReferenceCSRNopBindings CSRReadOnlyReferenceDecode CSRReadOnlyReferenceDecodeMath CSRRegisterSourceKindDecode CSRReferenceSourceIndexMath ParameterizedRFTransitionCone LoExpressionFacts DecoderMaskProjection.
Module CSRReferenceSourceGuards.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Section Edge.
Context {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
Let te:=ActualFlatEdgeView.ActualFlatEdgeView.view_types view.
Lemma guard_7 : CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern 7 (Store.acc 14936%num store) -> Store.acc 15276%num store=[::true].
Proof.
 move=> Pattern.
 have Class:List.In 7 CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.operations by unfold CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.operations,CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations;do 5 right;left;reflexivity.
 have T14936:=ReferenceCSRNop.ReferenceCSRNop.decoded_type view.
 have Tmasked:=CSRReadOnlyReferenceDecode.CSRReadOnlyReferenceDecode.checked_types view (40510%num) ltac:(unfold ReferenceCSRNopBindings.ReferenceCSRNopBindings.targets32;do 0 right;left;reflexivity).
 have Mask:zext 17 (from_nat 15 28799)=CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.mask32 by vm_compute;reflexivity.
 have Nmasked:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40510%num) _ ltac:(apply ReferenceCSRNopBindings.ReferenceCSRNopBindings.pending;unfold ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 0 right;left;reflexivity).
 have [_ Emasked]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40510%num) _ Nmasked Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Emasked.
 cbn [LoFirrtl.type_of_fexpr] in Emasked. rewrite T14936 in Emasked.
 change (Store.acc (40510%num) store=LoCircuit.LoCircuit.fit (Fuint 32) (andB (zext 0 (Store.acc 14936%num store)) (zext 17 (from_nat 15 28799)))) in Emasked.
 rewrite zext0 Mask ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.mask32_low (CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.pattern32 7 _ Class Pattern) in Emasked.
 have Ngate:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (15276%num) _ ltac:(apply ReferenceCSRNopBindings.ReferenceCSRNopBindings.pending;unfold ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 1 right;left;reflexivity).
 have [_ Egate]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (15276%num) _ Ngate Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Egate.
 cbn [LoFirrtl.type_of_fexpr] in Egate. rewrite Tmasked in Egate.
 change (Store.acc (15276%num) store=LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.binop_bcmp Beq (from_nat 15 28787) (Store.acc (40510%num) store))) in Egate.
 rewrite Emasked in Egate.
 have Compare:= CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.own_comparison 7 Class.
 cbn [CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.literal_width] in Compare. rewrite Compare in Egate. exact Egate.
Qed.
Lemma guard_6 : CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern 6 (Store.acc 14936%num store) -> Store.acc 16207%num store=[::true].
Proof.
 move=> Pattern.
 have Class:List.In 6 CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.operations by unfold CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.operations,CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations;do 4 right;left;reflexivity.
 have T14936:=ReferenceCSRNop.ReferenceCSRNop.decoded_type view.
 have Tmasked:=CSRReadOnlyReferenceDecode.CSRReadOnlyReferenceDecode.checked_types view (40509%num) ltac:(unfold ReferenceCSRNopBindings.ReferenceCSRNopBindings.targets32;do 1 right;left;reflexivity).
 have Mask:zext 17 (from_nat 15 28799)=CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.mask32 by vm_compute;reflexivity.
 have Nmasked:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40509%num) _ ltac:(apply ReferenceCSRNopBindings.ReferenceCSRNopBindings.pending;unfold ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 2 right;left;reflexivity).
 have [_ Emasked]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40509%num) _ Nmasked Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Emasked.
 cbn [LoFirrtl.type_of_fexpr] in Emasked. rewrite T14936 in Emasked.
 change (Store.acc (40509%num) store=LoCircuit.LoCircuit.fit (Fuint 32) (andB (zext 0 (Store.acc 14936%num store)) (zext 17 (from_nat 15 28799)))) in Emasked.
 rewrite zext0 Mask ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.mask32_low (CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.pattern32 6 _ Class Pattern) in Emasked.
 have Ngate:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (16207%num) _ ltac:(apply ReferenceCSRNopBindings.ReferenceCSRNopBindings.pending;unfold ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 3 right;left;reflexivity).
 have [_ Egate]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (16207%num) _ Ngate Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Egate.
 cbn [LoFirrtl.type_of_fexpr] in Egate. rewrite Tmasked in Egate.
 change (Store.acc (16207%num) store=LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.binop_bcmp Beq (from_nat 15 24691) (Store.acc (40509%num) store))) in Egate.
 rewrite Emasked in Egate.
 have Compare:= CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.own_comparison 6 Class.
 cbn [CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.literal_width] in Compare. rewrite Compare in Egate. exact Egate.
Qed.
Lemma guard_5 : CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern 5 (Store.acc 14936%num store) -> Store.acc 17133%num store=[::true].
Proof.
 move=> Pattern.
 have Class:List.In 5 CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.operations by unfold CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.operations,CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations;do 3 right;left;reflexivity.
 have T14936:=ReferenceCSRNop.ReferenceCSRNop.decoded_type view.
 have Tmasked:=CSRReadOnlyReferenceDecode.CSRReadOnlyReferenceDecode.checked_types view (40508%num) ltac:(unfold ReferenceCSRNopBindings.ReferenceCSRNopBindings.targets32;do 2 right;left;reflexivity).
 have Mask:zext 17 (from_nat 15 28799)=CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.mask32 by vm_compute;reflexivity.
 have Nmasked:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40508%num) _ ltac:(apply ReferenceCSRNopBindings.ReferenceCSRNopBindings.pending;unfold ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 4 right;left;reflexivity).
 have [_ Emasked]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40508%num) _ Nmasked Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Emasked.
 cbn [LoFirrtl.type_of_fexpr] in Emasked. rewrite T14936 in Emasked.
 change (Store.acc (40508%num) store=LoCircuit.LoCircuit.fit (Fuint 32) (andB (zext 0 (Store.acc 14936%num store)) (zext 17 (from_nat 15 28799)))) in Emasked.
 rewrite zext0 Mask ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.mask32_low (CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.pattern32 5 _ Class Pattern) in Emasked.
 have Ngate:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (17133%num) _ ltac:(apply ReferenceCSRNopBindings.ReferenceCSRNopBindings.pending;unfold ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 5 right;left;reflexivity).
 have [_ Egate]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (17133%num) _ Ngate Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Egate.
 cbn [LoFirrtl.type_of_fexpr] in Egate. rewrite Tmasked in Egate.
 change (Store.acc (17133%num) store=LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.binop_bcmp Beq (from_nat 15 20595) (Store.acc (40508%num) store))) in Egate.
 rewrite Emasked in Egate.
 have Compare:= CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.own_comparison 5 Class.
 cbn [CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.literal_width] in Compare. rewrite Compare in Egate. exact Egate.
Qed.
Lemma guard_3 : CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern 3 (Store.acc 14936%num store) -> Store.acc 18066%num store=[::true].
Proof.
 move=> Pattern.
 have Class:List.In 3 CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.operations by unfold CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.operations,CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations;do 2 right;left;reflexivity.
 have T14936:=ReferenceCSRNop.ReferenceCSRNop.decoded_type view.
 have Tmasked:=CSRReadOnlyReferenceDecode.CSRReadOnlyReferenceDecode.checked_types view (40507%num) ltac:(unfold ReferenceCSRNopBindings.ReferenceCSRNopBindings.targets32;do 3 right;left;reflexivity).
 have Mask:zext 17 (from_nat 15 28799)=CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.mask32 by vm_compute;reflexivity.
 have Nmasked:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40507%num) _ ltac:(apply ReferenceCSRNopBindings.ReferenceCSRNopBindings.pending;unfold ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 6 right;left;reflexivity).
 have [_ Emasked]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40507%num) _ Nmasked Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Emasked.
 cbn [LoFirrtl.type_of_fexpr] in Emasked. rewrite T14936 in Emasked.
 change (Store.acc (40507%num) store=LoCircuit.LoCircuit.fit (Fuint 32) (andB (zext 0 (Store.acc 14936%num store)) (zext 17 (from_nat 15 28799)))) in Emasked.
 rewrite zext0 Mask ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.mask32_low (CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.pattern32 3 _ Class Pattern) in Emasked.
 have Ngate:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (18066%num) _ ltac:(apply ReferenceCSRNopBindings.ReferenceCSRNopBindings.pending;unfold ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 7 right;left;reflexivity).
 have [_ Egate]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (18066%num) _ Ngate Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Egate.
 cbn [LoFirrtl.type_of_fexpr] in Egate. rewrite Tmasked in Egate.
 change (Store.acc (18066%num) store=LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.binop_bcmp Beq (from_nat 14 12403) (Store.acc (40507%num) store))) in Egate.
 rewrite Emasked in Egate.
 have Compare:= CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.own_comparison 3 Class.
 cbn [CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.literal_width] in Compare. rewrite Compare in Egate. exact Egate.
Qed.
Lemma guard_2 : CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern 2 (Store.acc 14936%num store) -> Store.acc 18992%num store=[::true].
Proof.
 move=> Pattern.
 have Class:List.In 2 CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.operations by unfold CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.operations,CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations;do 1 right;left;reflexivity.
 have T14936:=ReferenceCSRNop.ReferenceCSRNop.decoded_type view.
 have Tmasked:=CSRReadOnlyReferenceDecode.CSRReadOnlyReferenceDecode.checked_types view (40506%num) ltac:(unfold ReferenceCSRNopBindings.ReferenceCSRNopBindings.targets32;do 4 right;left;reflexivity).
 have Mask:zext 17 (from_nat 15 28799)=CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.mask32 by vm_compute;reflexivity.
 have Nmasked:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40506%num) _ ltac:(apply ReferenceCSRNopBindings.ReferenceCSRNopBindings.pending;unfold ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 8 right;left;reflexivity).
 have [_ Emasked]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40506%num) _ Nmasked Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Emasked.
 cbn [LoFirrtl.type_of_fexpr] in Emasked. rewrite T14936 in Emasked.
 change (Store.acc (40506%num) store=LoCircuit.LoCircuit.fit (Fuint 32) (andB (zext 0 (Store.acc 14936%num store)) (zext 17 (from_nat 15 28799)))) in Emasked.
 rewrite zext0 Mask ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.mask32_low (CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.pattern32 2 _ Class Pattern) in Emasked.
 have Ngate:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (18992%num) _ ltac:(apply ReferenceCSRNopBindings.ReferenceCSRNopBindings.pending;unfold ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 9 right;left;reflexivity).
 have [_ Egate]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (18992%num) _ Ngate Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Egate.
 cbn [LoFirrtl.type_of_fexpr] in Egate. rewrite Tmasked in Egate.
 change (Store.acc (18992%num) store=LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.binop_bcmp Beq (from_nat 14 8307) (Store.acc (40506%num) store))) in Egate.
 rewrite Emasked in Egate.
 have Compare:= CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.own_comparison 2 Class.
 cbn [CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.literal_width] in Compare. rewrite Compare in Egate. exact Egate.
Qed.
Lemma guard_1 : CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern 1 (Store.acc 14936%num store) -> Store.acc 19917%num store=[::true].
Proof.
 move=> Pattern.
 have Class:List.In 1 CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.operations by unfold CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.operations,CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations;do 0 right;left;reflexivity.
 have T14936:=ReferenceCSRNop.ReferenceCSRNop.decoded_type view.
 have Tmasked:=CSRReadOnlyReferenceDecode.CSRReadOnlyReferenceDecode.checked_types view (40505%num) ltac:(unfold ReferenceCSRNopBindings.ReferenceCSRNopBindings.targets32;do 5 right;left;reflexivity).
 have Mask:zext 17 (from_nat 15 28799)=CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.mask32 by vm_compute;reflexivity.
 have Nmasked:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40505%num) _ ltac:(apply ReferenceCSRNopBindings.ReferenceCSRNopBindings.pending;unfold ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 10 right;left;reflexivity).
 have [_ Emasked]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40505%num) _ Nmasked Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Emasked.
 cbn [LoFirrtl.type_of_fexpr] in Emasked. rewrite T14936 in Emasked.
 change (Store.acc (40505%num) store=LoCircuit.LoCircuit.fit (Fuint 32) (andB (zext 0 (Store.acc 14936%num store)) (zext 17 (from_nat 15 28799)))) in Emasked.
 rewrite zext0 Mask ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.mask32_low (CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.pattern32 1 _ Class Pattern) in Emasked.
 have Ngate:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (19917%num) _ ltac:(apply ReferenceCSRNopBindings.ReferenceCSRNopBindings.pending;unfold ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 11 right;left;reflexivity).
 have [_ Egate]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (19917%num) _ Ngate Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Egate.
 cbn [LoFirrtl.type_of_fexpr] in Egate. rewrite Tmasked in Egate.
 change (Store.acc (19917%num) store=LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.binop_bcmp Beq (from_nat 13 4211) (Store.acc (40505%num) store))) in Egate.
 rewrite Emasked in Egate.
 have Compare:= CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.own_comparison 1 Class.
 cbn [CSRReferenceSourceIndexMath.CSRReferenceSourceIndexMath.literal_width] in Compare. rewrite Compare in Egate. exact Egate.
Qed.
End Edge.
Print Assumptions guard_1.
Print Assumptions guard_7.
End CSRReferenceSourceGuards.
