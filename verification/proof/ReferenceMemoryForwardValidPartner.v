From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone LoExpressionFacts ReferenceMemoryForwardValidMask ReferenceMemoryForwardValidPartnerBindings ReferenceMemoryForwardValidPartnerFields ReferenceMemoryForwardValidPartnerMath.
Module ReferenceMemoryForwardValidPartner.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module C:=LoCircuit.LoCircuit.
Module B:=ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.
Module PB:=ReferenceMemoryForwardValidPartnerBindings.ReferenceMemoryForwardValidPartnerBindings.
Module F:=ReferenceMemoryForwardValidPartnerFields.ReferenceMemoryForwardValidPartnerFields.
Module M:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.
Module W:=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.
Definition legal_rd r store := match B.partner r with None=>True |Some _=>extract 11 7(Store.acc 14936%num store)<>zeros 5 end.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids.
Section Edge.
Context {choices phase previous inputs states} (view:V.edge_view choices phase previous inputs states).
Let store:=A.lane_store view.
Let te:=V.view_types view.
Lemma type_40692 : TE.vtyp (40692%num) te=Fuint 5.
Proof.
 have Node:=V.view_nodes view (40692%num) _ ltac:(apply PB.pending;unfold PB.statements;do 0 right;left;reflexivity).
 exact (proj1 Node).
Qed.
Lemma type_41051 : TE.vtyp (41051%num) te=Fuint 5.
Proof.
 have Node:=V.view_nodes view (41051%num) _ ltac:(apply PB.pending;unfold PB.statements;do 1 right;left;reflexivity).
 exact (proj1 Node).
Qed.
Lemma actual_partner_field r p field : List.In r B.selectors -> B.partner r=Some(p,field) ->
 Store.acc field store=extract 11 7(Store.acc 14936%num store) /\ TE.vtyp field te=Fuint 5.
Proof.
 move=> Member Partner. unfold B.selectors in Member.
 destruct Member as [Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|Empty]]]]]]]]]]]]]]]]]]]; try contradiction; subst r; cbn in Partner; try discriminate; inversion Partner; subst p field.
 - exact (conj (F.field_40692 view) type_40692).
 - exact (conj (F.field_41051 view) type_41051).
Qed.
Theorem actual_class_guard r : List.In r B.selectors -> legal_rd r store ->
 andB(low 32(Store.acc 14936%num store))(W.ref_mask r)=W.ref_literal r ->
 Store.acc(B.class_guard r) store=[::true].
Proof.
 move=> Member Legal Pattern.
 destruct(B.partner r) as [[p field]|] eqn:Partner.
 - have [Field FieldType]:=actual_partner_field r p field Member Partner.
   have Guard:=M.actual_mask_guard view r Member Pattern.
   have PN:=V.view_nodes view p
    (@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T field)(@Econst VarOrder.T(Fuint 1)[::false]))
    ltac:(apply(B.extra_node_pending r);first exact Member;unfold B.extra_nodes;rewrite Partner;cbn[List.In];tauto).
   have CN:=V.view_nodes view (B.class_guard r)
    (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T(B.guard_id r))(@Eref VarOrder.T p))
    ltac:(apply(B.extra_node_pending r);first exact Member;unfold B.extra_nodes;rewrite Partner;cbn[List.In];tauto).
   have TC:=proj1(W.compare_equation view r Member).
   have TP:=proj1 PN.
   change (TE.vtyp(B.guard_id r) te=Fuint 1) in TC.
   change (TE.vtyp p te=Fuint 1) in TP.
   have [_ EP]:=P.node_legacy choices phase [::] te store p _ PN Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary P.value_ref P.value_literal in EP.
   cbn [LoFirrtl.type_of_fexpr] in EP. rewrite FieldType in EP.
   change (Store.acc p store=C.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq (Store.acc field store) [::false])) in EP.
   unfold legal_rd in Legal. rewrite Partner in Legal.
   rewrite Field (ReferenceMemoryForwardValidPartnerMath.ReferenceMemoryForwardValidPartnerMath.nonzero_rd (extract 11 7(Store.acc 14936%num store)) ltac:(by rewrite size_extract) Legal) in EP.
   change (Store.acc p store=[::true]) in EP.
   have [_ EC]:=P.node_legacy choices phase [::] te store (B.class_guard r) _ CN Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary !P.value_ref in EC.
   cbn [LoFirrtl.type_of_fexpr] in EC. rewrite TC TP in EC.
   rewrite Guard EP in EC. exact EC.
 - exact (M.actual_class_without_partner view r Member Partner Pattern).
Qed.
End Edge.
Print Assumptions actual_class_guard.
End ReferenceMemoryForwardValidPartner.
