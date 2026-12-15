From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTLSUInputBindings RFWriteCone LoExpressionFacts EXValidFields EXValidBindings EXWBCheckerTokenStep MemoryQueueStateCarry DUTAdd64Cone.
From NutProof Require PipelineEmptyWBNoFlushBindings BooleanNodeZero.
Module DUTLSUInputNoFlush.


Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac input_member := apply DUTLSUInputBindings.DUTLSUInputBindings.member_pending;
 cbn [DUTLSUInputBindings.DUTLSUInputBindings.statements List.In]; tauto.
Ltac input_type := apply DUTLSUInputBindings.DUTLSUInputBindings.wire_type;
 cbn [DUTLSUInputBindings.DUTLSUInputBindings.wires List.In]; tauto.
Lemma value_constant typ word store te :
 firrtl.LoCircuit.LoCircuit.value (@Econst VarOrder.T typ word) store te =
 match typ with Fuint width => zext (width-size word) word
 | Fsint width => sext (width-size word) word | _ => word end.
Proof. destruct typ; reflexivity. Qed.
Lemma flushed_ex_disables_lsu choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (7951%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true] ->
 Store.acc (41573%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=> Invalid.
 have T7967:TE.vtyp (7967%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by input_type.
 have T8009:TE.vtyp (8009%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by input_type.
 have T7951:TE.vtyp (7951%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by input_type.
 have T41573:TE.vtyp (41573%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by input_type.
 have [T41820 E41820] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41820%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7967%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) ltac:(input_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41820.
 rewrite ?T7967 ?T8009 ?T7951 ?T41573 in T41820.
 rewrite ?value_binary ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E41820.
 cbn [LoFirrtl.type_of_fexpr] in E41820.
 rewrite ?T7967 ?T8009 ?T7951 ?T41573 ?Invalid  in E41820.
 have [T41819 E41819] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41819%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41820%num)) (@Eref VarOrder.T (8009%num))) ltac:(input_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41819.
 rewrite ?T7967 ?T8009 ?T7951 ?T41573 ?T41820 in T41819.
 rewrite ?value_binary ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E41819.
 cbn [LoFirrtl.type_of_fexpr] in E41819.
 rewrite ?T7967 ?T8009 ?T7951 ?T41573 ?T41820 ?Invalid ?E41820 in E41819.
 have [T41818 E41818] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41818%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7951%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(input_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41818.
 rewrite ?T7967 ?T8009 ?T7951 ?T41573 ?T41820 ?T41819 in T41818.
 rewrite ?value_binary ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E41818.
 cbn [LoFirrtl.type_of_fexpr] in E41818.
 rewrite ?T7967 ?T8009 ?T7951 ?T41573 ?T41820 ?T41819 ?Invalid ?E41820 ?E41819 in E41818.
 have [T41792 E41792] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41792%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41819%num)) (@Eref VarOrder.T (41818%num))) ltac:(input_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41792.
 rewrite ?T7967 ?T8009 ?T7951 ?T41573 ?T41820 ?T41819 ?T41818 in T41792.
 have RightFalse:Store.acc 41818%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false]by exact E41818.
 have Zero:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))41792%num 41819%num 41818%num T41819 T41818(or_intror RightFalse)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41792%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 41819%num)(@Eref VarOrder.T 41818%num))ltac:(input_member)).
 have[T41572 E41572]:=RFWriteCone.RFWriteCone.node_legacy choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))_ _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41572%num(@Eref VarOrder.T 41792%num)ltac:(input_member))Logic.eq_refl.
 rewrite RFWriteCone.RFWriteCone.value_ref in E41572. cbn[LoFirrtl.type_of_fexpr]in E41572. rewrite T41792 Zero in E41572.
 have Output:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41573%num 41572%num 1 ltac:(input_member)T41573.
 change(Store.acc 41572%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false])in E41572.
 by rewrite Output E41572.

Qed.
Theorem active_input_no_flush choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Active.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7951%num 7950%num 1
 ltac:(apply PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.control_equation_pending;cbn[PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.control_equation_statements List.In];tauto)
 ltac:(apply DUTLSUInputBindings.DUTLSUInputBindings.wire_type;cbn[DUTLSUInputBindings.DUTLSUInputBindings.wires List.In];tauto).
 have Width:size(Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[bit Word]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ Width.
 destruct bit;last exact Word.
 have Disabled:=flushed_ex_disables_lsu choices phase previous inputs states view Word.
 rewrite Disabled in Active. discriminate Active.
Qed.
Print Assumptions flushed_ex_disables_lsu.
Print Assumptions active_input_no_flush.
End DUTLSUInputNoFlush.
