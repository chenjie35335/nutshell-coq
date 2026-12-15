From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone LoExpressionFacts ReferenceMemoryForwardValidMask ReferenceMemoryForwardValidPartnerBindings ReferenceMemoryForwardValidPartnerFields ReferenceMemoryForwardValidPartnerMath.
Module ReferenceMemoryForwardValidPartner.









Definition legal_rd r store := match NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.partner r with None=>True |Some _=>extract 11 7(Store.acc 14936%num store)<>zeros 5 end.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env firrtl.LoCircuit.LoCircuit.reg_ids.
Section Edge.
Context {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view.
Let te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view.
Lemma type_40692 : TE.vtyp (40692%num) te=Fuint 5.
Proof.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40692%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidPartnerBindings.ReferenceMemoryForwardValidPartnerBindings.pending;unfold NutProof.ReferenceMemoryForwardValidPartnerBindings.ReferenceMemoryForwardValidPartnerBindings.statements;do 0 right;left;reflexivity).
 exact (proj1 Node).
Qed.
Lemma type_41051 : TE.vtyp (41051%num) te=Fuint 5.
Proof.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41051%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidPartnerBindings.ReferenceMemoryForwardValidPartnerBindings.pending;unfold NutProof.ReferenceMemoryForwardValidPartnerBindings.ReferenceMemoryForwardValidPartnerBindings.statements;do 1 right;left;reflexivity).
 exact (proj1 Node).
Qed.
Lemma actual_partner_field r p field : List.In r NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors -> NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.partner r=Some(p,field) ->
 Store.acc field store=extract 11 7(Store.acc 14936%num store) /\ TE.vtyp field te=Fuint 5.
Proof.
 move=> Member Partner. unfold NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors in Member.
 destruct Member as [Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|Empty]]]]]]]]]]]]]]]]]]]; try contradiction; subst r; cbn in Partner; try discriminate; inversion Partner; subst p field.
 - exact (conj (NutProof.ReferenceMemoryForwardValidPartnerFields.ReferenceMemoryForwardValidPartnerFields.field_40692 view) type_40692).
 - exact (conj (NutProof.ReferenceMemoryForwardValidPartnerFields.ReferenceMemoryForwardValidPartnerFields.field_41051 view) type_41051).
Qed.
Theorem actual_class_guard r : List.In r NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors -> legal_rd r store ->
 andB(low 32(Store.acc 14936%num store))(NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask r)=NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal r ->
 Store.acc(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r) store=[::true].
Proof.
 move=> Member Legal Pattern.
 destruct(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.partner r) as [[p field]|] eqn:Partner.
 - have [Field FieldType]:=actual_partner_field r p field Member Partner.
   have Guard:=NutProof.ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view r Member Pattern.
   have PN:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view p
    (@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T field)(@Econst VarOrder.T(Fuint 1)[::false]))
    ltac:(apply(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.extra_node_pending r);first exact Member;unfold NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.extra_nodes;rewrite Partner;cbn[List.In];tauto).
   have CN:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r)
    (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.guard_id r))(@Eref VarOrder.T p))
    ltac:(apply(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.extra_node_pending r);first exact Member;unfold NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.extra_nodes;rewrite Partner;cbn[List.In];tauto).
   have TC:=proj1(NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.compare_equation view r Member).
   have TP:=proj1 PN.
   change (TE.vtyp(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.guard_id r) te=Fuint 1) in TC.
   change (TE.vtyp p te=Fuint 1) in TP.
   have [_ EP]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store p _ PN Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in EP.
   cbn [LoFirrtl.type_of_fexpr] in EP. rewrite FieldType in EP.
   change (Store.acc p store=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq (Store.acc field store) [::false])) in EP.
   unfold legal_rd in Legal. rewrite Partner in Legal.
   rewrite Field (ReferenceMemoryForwardValidPartnerMath.ReferenceMemoryForwardValidPartnerMath.nonzero_rd (extract 11 7(Store.acc 14936%num store)) ltac:(by rewrite size_extract) Legal) in EP.
   change (Store.acc p store=[::true]) in EP.
   have [_ EC]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r) _ CN Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in EC.
   cbn [LoFirrtl.type_of_fexpr] in EC. rewrite TC TP in EC.
   rewrite Guard EP in EC. exact EC.
 - exact (NutProof.ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_class_without_partner view r Member Partner Pattern).
Qed.
End Edge.
Print Assumptions actual_class_guard.
End ReferenceMemoryForwardValidPartner.
