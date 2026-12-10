From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ReferenceX0ValueBindings ReferenceX0DirectRegisterView ActualFlatEdgeView ActualRegisterLane LoExpressionFacts ParameterizedRFTransitionCone.
Module ReferenceX0DirectStep.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp LoCircuit.LoCircuit.fit.
Ltac member := apply ReferenceX0ValueBindings.ReferenceX0ValueBindings.statement_pending;cbn [ReferenceX0ValueBindings.ReferenceX0ValueBindings.statements List.In];tauto.
Ltac typed := apply ReferenceX0ValueBindings.ReferenceX0ValueBindings.field_type;cbn [ReferenceX0ValueBindings.ReferenceX0ValueBindings.typed_fields List.In];tauto.
Theorem next_zero {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (9763%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 64 false ->
 Store.acc (9763%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = nseq 64 false.
Proof.
 move=> CurrentZero.
 have T9764:TE.vtyp (9764%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T9914:TE.vtyp (9914%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have Now:=ReferenceX0ValueBindings.ReferenceX0ValueBindings.reference view (9764%num) (9763%num) 64
 ltac:(cbn [ReferenceX0ValueBindings.ReferenceX0ValueBindings.statements List.In];tauto) ltac:(cbn [ReferenceX0ValueBindings.ReferenceX0ValueBindings.typed_fields List.In];tauto).
 rewrite CurrentZero ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Now; last by vm_compute.
 have [T14783 E14783]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (14783%num) _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14783%num) ((@Eref VarOrder.T (9764%num))) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T14783.
 rewrite ?T9764 ?T9914 in T14783.
 cbn in T14783.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E14783.
 cbn [LoFirrtl.type_of_fexpr] in E14783.
 rewrite ?T9764 ?T9914 ?T14783 in E14783.
 have [T14613 E14613]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (14613%num) _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14613%num) ((@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (14783%num)))) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T14613.
 rewrite ?T9764 ?T9914 ?T14783 in T14613.
 cbn in T14613.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E14613.
 cbn [LoFirrtl.type_of_fexpr] in E14613.
 rewrite ?T9764 ?T9914 ?T14783 ?T14613 in E14613.
 have [T10238 E10238]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (10238%num) _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (10238%num) ((@Eref VarOrder.T (14613%num))) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T10238.
 rewrite ?T9764 ?T9914 ?T14783 ?T14613 in T10238.
 cbn in T10238.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E10238.
 cbn [LoFirrtl.type_of_fexpr] in E10238.
 rewrite ?T9764 ?T9914 ?T14783 ?T14613 ?T10238 in E10238.
 have [T9915 E9915]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (9915%num) _
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9915%num) ((@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T9915.
 rewrite ?T9764 ?T9914 ?T14783 ?T14613 ?T10238 in T9915.
 cbn in T9915.
 rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E9915.
 cbn [LoFirrtl.type_of_fexpr] in E9915.
 rewrite ?T9764 ?T9914 ?T14783 ?T14613 ?T10238 ?T9915 in E9915.
 rewrite Now ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in E14783; last by vm_compute.
 rewrite E14783 in E14613.
 have ZeroPad:zext 63 [::false]=nseq 64 false by vm_compute.
 have MuxZero:Store.acc (14613%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=nseq 64 false.
 { rewrite E14613.
   case Valid:(is_zero(Store.acc (9772%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)));
   cbn -[LoCircuit.LoCircuit.fit zext]; rewrite ?zext0 ?ZeroPad ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width;
   [reflexivity|by vm_compute|reflexivity|by vm_compute]. }
 rewrite MuxZero ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in E10238; last by vm_compute.
 have Output:=ReferenceX0ValueBindings.ReferenceX0ValueBindings.reference view (9914%num) (10238%num) 64
 ltac:(cbn [ReferenceX0ValueBindings.ReferenceX0ValueBindings.statements List.In];tauto) ltac:(cbn [ReferenceX0ValueBindings.ReferenceX0ValueBindings.typed_fields List.In];tauto).
 rewrite E10238 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Output; last by vm_compute.
 change (Store.acc (9915%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(nseq 64 false)) in E9915.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in E9915; last by vm_compute.
 have [word [Value Next]]:=ReferenceX0DirectRegisterView.ReferenceX0DirectRegisterView.next_driver view.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value ReferenceX0DirectRegisterView.ReferenceX0DirectRegisterView.driver choices phase [::] (LoFormalExpr.LoFormalExpr.ConnectionBody (9763%num))
 (ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view) erefl) in Value.
 have Word:=Some_inj Value; subst word.
 unfold ReferenceX0DirectRegisterView.ReferenceX0DirectRegisterView.driver in Next; rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Next.
 cbn [LoFirrtl.type_of_fexpr] in Next.
 rewrite T9915 T9914 E9915 Output in Next.
 have Padding:zext 0 (nseq 64 false)=nseq 64 false by rewrite zext0.
 case Reset:(is_zero(Store.acc (8902%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))) in Next;
 cbn -[LoCircuit.LoCircuit.fit zext] in Next; rewrite ?Padding ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Next;
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Next; [exact Next|by vm_compute|exact Next|by vm_compute].
Qed.
Print Assumptions next_zero.
End ReferenceX0DirectStep.
