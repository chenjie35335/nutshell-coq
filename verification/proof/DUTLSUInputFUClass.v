From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTLSUInputBindings RFWriteCone LoExpressionFacts EXValidFields EXValidBindings EXWBCheckerTokenStep MemoryQueueStateCarry DUTAdd64Cone DUTIssueControlContract BooleanNodeZero.
Module DUTLSUInputFUClass.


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
Lemma non_lsu_disables_input choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (7967%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))<>from_nat 3 1 ->
 Store.acc (41573%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=> Wrong.
 have T7967:TE.vtyp (7967%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by input_type.
 have T8009:TE.vtyp (8009%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by input_type.
 have T7951:TE.vtyp (7951%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by input_type.
 have T41573:TE.vtyp (41573%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by input_type.
 have [T41820 E41820] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41820%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7967%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) ltac:(input_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41820.
 rewrite ?T7967 ?T8009 ?T7951 ?T41573 in T41820.
 rewrite ?value_binary ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E41820.
 cbn [LoFirrtl.type_of_fexpr] in E41820.
 rewrite ?T7967 ?T8009 ?T7951 ?T41573   in E41820.
 have FUWidth:size(Store.acc 7967%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=3.
 { rewrite (DUTIssueControlContract.DUTIssueControlContract.observed_fu view) dut_fit_uint_low size_low. reflexivity. }
 cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp] in E41820.
 rewrite FUWidth in E41820.
 rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in E41820.
 change (Store.acc 41820%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)[::Store.acc 7967%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))==from_nat 3 1]) in E41820.
 have NotEqual:(Store.acc 7967%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))==from_nat 3 1)=false.
 { case Match:(Store.acc 7967%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))==from_nat 3 1); last reflexivity.
   exfalso. exact(Wrong (eqP Match)). }
 rewrite NotEqual in E41820.
 have Zero41820:Store.acc 41820%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] by exact E41820.
 have Node41819:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41819%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 41820%num)(@Eref VarOrder.T 8009%num)) ltac:(input_member).
 have T41819:=proj1 Node41819. cbn [LoFirrtl.type_of_fexpr] in T41819. rewrite T41820 T8009 in T41819.
 have Zero41819:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) 41819%num 41820%num 8009%num T41820 T8009 (or_introl Zero41820) Node41819.
 have Node41818:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41818%num (@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 7951%num)(@Econst VarOrder.T(Fuint 1)[::false])) ltac:(input_member).
 have T41818:=proj1 Node41818. change (TE.vtyp 41818%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T41818.
 have Node41792:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41792%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 41819%num)(@Eref VarOrder.T 41818%num)) ltac:(input_member).
 have T41792:=proj1 Node41792. cbn [LoFirrtl.type_of_fexpr] in T41792. rewrite T41819 T41818 in T41792.
 have Zero41792:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) 41792%num 41819%num 41818%num T41819 T41818 (or_introl Zero41819) Node41792.
 have [Type41572 Value41572]:=RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41572%num (@Eref VarOrder.T 41792%num) ltac:(input_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Type41572. rewrite T41792 in Type41572.
 rewrite RFWriteCone.RFWriteCone.value_ref in Value41572.
 cbn [LoFirrtl.type_of_fexpr] in Value41572. rewrite T41792 Zero41792 in Value41572.
 have Output:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41573%num 41572%num 1 ltac:(input_member) T41573.
 rewrite Value41572 in Output. exact Output.
Qed.
Theorem input_active_fu_one choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc 41573%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 Store.acc 7967%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 1.
Proof.
 intros Active. case Match:(Store.acc 7967%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))==from_nat 3 1).
 - exact(eqP Match).
 - have Wrong:Store.acc 7967%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))<>from_nat 3 1.
   { intros Equal. by rewrite Equal eqxx in Match. }
   have Disabled:=non_lsu_disables_input choices phase previous inputs states view Wrong.
   rewrite Disabled in Active. discriminate Active.
Qed.
Print Assumptions input_active_fu_one.
End DUTLSUInputFUClass.
