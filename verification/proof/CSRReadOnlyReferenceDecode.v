From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane ActualSelectedNodeEquations ReferenceCSRNop ReferenceCSRNopBindings TypeFlowCertificates ParameterizedRFTransitionCone LoExpressionFacts DecoderMaskProjection CSRRegisterSourceKindDecode CSRReadOnlyReferenceDecodeMath CSRProofSupportMscratchReferenceReadOnly.
Module CSRReadOnlyReferenceDecode.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module B:=ReferenceCSRNopBindings.ReferenceCSRNopBindings.
Module D:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.
Module M:=CSRReadOnlyReferenceDecodeMath.CSRReadOnlyReferenceDecodeMath.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids.
Section Edge.
Context {choices phase previous inputs states} (view:V.edge_view choices phase previous inputs states).
Let store:=A.lane_store view.
Let te:=V.view_types view.
Lemma checked_types : forall id, List.In id B.targets32 -> TE.vtyp id te=Fuint 32.
Proof.
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view B.statements B.source_nodes B.pending.
 have Equations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::] te store B.statements Facts.
 have Front:TypeFlowCertificates.frontier_type_facts te B.frontier.
 { unfold TypeFlowCertificates.frontier_type_facts,B.frontier. constructor; first exact (ReferenceCSRNop.ReferenceCSRNop.decoded_type view). constructor. }
 exact (TypeFlowCertificates.checked_type_targets_sound B.frontier B.statements B.targets32 (Fuint 32) te Front Equations B.cert32).
Qed.
Theorem actual_overwrite_guards_disabled op : List.In op M.operations ->
 D.pattern op (Store.acc 14936%num store) ->
 Store.acc 17133%num store=[::false] /\ Store.acc 19917%num store=[::false].
Proof.
 move=> Class Pattern.
 have T14936:=ReferenceCSRNop.ReferenceCSRNop.decoded_type view.
 have Mask:zext 17 (from_nat 15 28799)=M.mask32 by vm_compute;reflexivity.
 have T40508:=checked_types (40508%num) ltac:(unfold B.targets32;do 2 right;left;reflexivity).
 have N40508:=V.view_nodes view (40508%num) _ ltac:(apply B.pending;unfold B.statements;do 4 right;left;reflexivity).
 have [_ E40508]:=P.node_legacy choices phase [::] te store (40508%num) _ N40508 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary P.value_ref P.value_literal in E40508.
 cbn [LoFirrtl.type_of_fexpr] in E40508. rewrite T14936 in E40508.
 change (Store.acc (40508%num) store=C.fit (Fuint 32) (andB (zext 0 (Store.acc 14936%num store)) (zext 17 (from_nat 15 28799)))) in E40508.
 rewrite zext0 Mask P.fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB M.mask32_low
   (M.pattern32 op _ Class Pattern) in E40508.
 have N17133:=V.view_nodes view (17133%num) _ ltac:(apply B.pending;unfold B.statements;do 5 right;left;reflexivity).
 have [_ E17133]:=P.node_legacy choices phase [::] te store (17133%num) _ N17133 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary P.value_literal P.value_ref in E17133.
 cbn [LoFirrtl.type_of_fexpr] in E17133. rewrite T40508 in E17133.
 change (Store.acc (17133%num) store=C.fit (Fuint 1) (LoFirrtl.binop_bcmp Beq (from_nat 15 20595) (Store.acc (40508%num) store))) in E17133.
 rewrite E40508 (M.exclude_csrrwi op Class) in E17133.
 change (Store.acc (17133%num) store=[::false]) in E17133.
 have T40505:=checked_types (40505%num) ltac:(unfold B.targets32;do 5 right;left;reflexivity).
 have N40505:=V.view_nodes view (40505%num) _ ltac:(apply B.pending;unfold B.statements;do 10 right;left;reflexivity).
 have [_ E40505]:=P.node_legacy choices phase [::] te store (40505%num) _ N40505 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary P.value_ref P.value_literal in E40505.
 cbn [LoFirrtl.type_of_fexpr] in E40505. rewrite T14936 in E40505.
 change (Store.acc (40505%num) store=C.fit (Fuint 32) (andB (zext 0 (Store.acc 14936%num store)) (zext 17 (from_nat 15 28799)))) in E40505.
 rewrite zext0 Mask P.fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB M.mask32_low
   (M.pattern32 op _ Class Pattern) in E40505.
 have N19917:=V.view_nodes view (19917%num) _ ltac:(apply B.pending;unfold B.statements;do 11 right;left;reflexivity).
 have [_ E19917]:=P.node_legacy choices phase [::] te store (19917%num) _ N19917 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary P.value_literal P.value_ref in E19917.
 cbn [LoFirrtl.type_of_fexpr] in E19917. rewrite T40505 in E19917.
 change (Store.acc (19917%num) store=C.fit (Fuint 1) (LoFirrtl.binop_bcmp Beq (from_nat 13 4211) (Store.acc (40505%num) store))) in E19917.
 rewrite E40505 (M.exclude_csrrw op Class) in E19917.
 change (Store.acc (19917%num) store=[::false]) in E19917.
 exact (conj E17133 E19917).
Qed.
Theorem actual_rmw_zero_index_holds op :
 List.In op M.operations -> D.pattern op (Store.acc 14936%num store) -> Store.acc 21679%num store=zeros 5 ->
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
