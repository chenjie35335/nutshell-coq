From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane ActualSelectedNodeEquations ReferenceCSRNop ReferenceCSRNopBindings TypeFlowCertificates ParameterizedRFTransitionCone LoExpressionFacts DecoderMaskProjection CSRRegisterSourceKindDecode CSRReadOnlyReferenceDecodeMath CSRProofSupportMscratchReferenceReadOnly.
Module CSRReadOnlyReferenceDecode.







Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env firrtl.LoCircuit.LoCircuit.reg_ids.
Section Edge.
Context {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view.
Let te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view.
Lemma checked_types : forall id, List.In id NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.targets32 -> TE.vtyp id te=Fuint 32.
Proof.
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.source_nodes NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.pending.
 have Equations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::] te store NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements Facts.
 have Front:TypeFlowCertificates.frontier_type_facts te NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.frontier.
 { unfold TypeFlowCertificates.frontier_type_facts,NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.frontier. constructor; first exact (ReferenceCSRNop.ReferenceCSRNop.decoded_type view). constructor. }
 exact (TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.frontier NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.targets32 (Fuint 32) te Front Equations NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.cert32).
Qed.
Theorem actual_overwrite_guards_disabled op : List.In op NutProof.CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.operations ->
 NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op (Store.acc 14936%num store) ->
 Store.acc 17133%num store=[::false] /\ Store.acc 19917%num store=[::false].
Proof.
 move=> Class Pattern.
 have T14936:=ReferenceCSRNop.ReferenceCSRNop.decoded_type view.
 have Mask:zext 17 (from_nat 15 28799)=NutProof.CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.mask32 by vm_compute;reflexivity.
 have T40508:=checked_types (40508%num) ltac:(unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.targets32;do 2 right;left;reflexivity).
 have N40508:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40508%num) _ ltac:(apply NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.pending;unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 4 right;left;reflexivity).
 have [_ E40508]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40508%num) _ N40508 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40508.
 cbn [LoFirrtl.type_of_fexpr] in E40508. rewrite T14936 in E40508.
 change (Store.acc (40508%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (andB (zext 0 (Store.acc 14936%num store)) (zext 17 (from_nat 15 28799)))) in E40508.
 rewrite zext0 Mask NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB NutProof.CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.mask32_low
   (NutProof.CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.pattern32 op _ Class Pattern) in E40508.
 have N17133:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (17133%num) _ ltac:(apply NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.pending;unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 5 right;left;reflexivity).
 have [_ E17133]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (17133%num) _ N17133 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E17133.
 cbn [LoFirrtl.type_of_fexpr] in E17133. rewrite T40508 in E17133.
 change (Store.acc (17133%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.binop_bcmp Beq (from_nat 15 20595) (Store.acc (40508%num) store))) in E17133.
 rewrite E40508 (NutProof.CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.exclude_csrrwi op Class) in E17133.
 change (Store.acc (17133%num) store=[::false]) in E17133.
 have T40505:=checked_types (40505%num) ltac:(unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.targets32;do 5 right;left;reflexivity).
 have N40505:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40505%num) _ ltac:(apply NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.pending;unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 10 right;left;reflexivity).
 have [_ E40505]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40505%num) _ N40505 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40505.
 cbn [LoFirrtl.type_of_fexpr] in E40505. rewrite T14936 in E40505.
 change (Store.acc (40505%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (andB (zext 0 (Store.acc 14936%num store)) (zext 17 (from_nat 15 28799)))) in E40505.
 rewrite zext0 Mask NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB NutProof.CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.mask32_low
   (NutProof.CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.pattern32 op _ Class Pattern) in E40505.
 have N19917:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (19917%num) _ ltac:(apply NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.pending;unfold NutProof.ReferenceCSRNopBindings.ReferenceCSRNopBindings.statements;do 11 right;left;reflexivity).
 have [_ E19917]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (19917%num) _ N19917 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E19917.
 cbn [LoFirrtl.type_of_fexpr] in E19917. rewrite T40505 in E19917.
 change (Store.acc (19917%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.binop_bcmp Beq (from_nat 13 4211) (Store.acc (40505%num) store))) in E19917.
 rewrite E40505 (NutProof.CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.exclude_csrrw op Class) in E19917.
 change (Store.acc (19917%num) store=[::false]) in E19917.
 exact (conj E17133 E19917).
Qed.
Theorem actual_rmw_zero_index_holds op :
 List.In op NutProof.CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.operations -> NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op (Store.acc 14936%num store) -> Store.acc 21679%num store=zeros 5 ->
 Store.acc 9834%num store=Store.acc 14660%num store.
Proof.
 move=> Class Pattern Zero. have [Immediate Register]:=actual_overwrite_guards_disabled op Class Pattern.
 apply (CSRProofSupportMscratchReferenceReadOnly.CSRProofSupportMscratchReferenceReadOnly.actual_zero_index_holds view Zero).
 - by rewrite Immediate.
 - by rewrite Register.
Qed.
End Edge.
Print Assumptions actual_overwrite_guards_disabled.
Print Assumptions actual_rmw_zero_index_holds.
End CSRReadOnlyReferenceDecode.
