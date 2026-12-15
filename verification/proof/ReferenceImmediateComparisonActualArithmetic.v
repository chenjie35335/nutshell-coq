From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel DUTAdd64Cone OriginalX0Assertion ReferenceComparisonArithmetic.
From NutProof Require ReferenceImmediateComparisonActualBindings ReferenceRFIndexedRead ReferenceBitwiseImmediatePaths.
Module ReferenceImmediateComparisonActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size NutProof.ReferenceImmediateComparisonActualBindings.ReferenceImmediateComparisonActualBindings.statements ->nth (@Sskip VarOrder.T) NutProof.ReferenceImmediateComparisonActualBindings.ReferenceImmediateComparisonActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ReferenceImmediateComparisonActualBindings.ReferenceImmediateComparisonActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) NutProof.ReferenceImmediateComparisonActualBindings.ReferenceImmediateComparisonActualBindings.statements n Bound). }
 have Tag:ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferenceImmediateComparisonActualBindings.ReferenceImmediateComparisonActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)NutProof.ReferenceImmediateComparisonActualBindings.ReferenceImmediateComparisonActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.

Lemma immediate_type_width {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 TE.vtyp 23896%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\size(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=64.
Proof.
 have E:=equation view 0 lo_module_0_stmt_25251 Logic.eq_refl Logic.eq_refl.
 have SourceType:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39351%num Logic.eq_refl.
 have[Typ Value]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)23896%num 39351%num E SourceType.
 split;first exact Typ. by rewrite Value size_low.
Qed.
Theorem unsigned_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34567%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zext 63[::(to_Zpos(low 64(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) <? to_Zpos(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))%Z].
Proof.
 have LeftType:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have[RightType RightSize]:=immediate_type_width view.
 have H0:=equation view 1 lo_module_0_stmt_30608 Logic.eq_refl Logic.eq_refl.
 have H1:=equation view 2 lo_module_0_stmt_30609 Logic.eq_refl Logic.eq_refl.
 have H2:=equation view 3 lo_module_0_stmt_30610 Logic.eq_refl Logic.eq_refl.
 have H3:=equation view 4 lo_module_0_stmt_30611 Logic.eq_refl Logic.eq_refl.
 have[LTyp Left]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 34570%num 20102%num H0 LeftType.
 have RTyp:=RightType.
 cbn[dut_add64_node_equation lo_module_0_stmt_30609]in H1.
 have[T Value]:=dut_add64_node_legacy_value choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ H1(Logic.eq_refl true).
 change(Store.acc 34569%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.ebinop_op(Bcomp Blt)(TE.vtyp 34570%num (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(TE.vtyp 23896%num (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(Store.acc 34570%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23896%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 rewrite LTyp RTyp in Value.
 have LSize:size(Store.acc 34570%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite Left size_low.
 have RSize:=RightSize.
 change(Store.acc 34569%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Blt(Store.acc 34570%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23896%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 cbn[LoFirrtl.binop_bcmp]in Value. rewrite LSize RSize maxnn subnn !zext0 in Value.
 change(Store.acc 34569%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::ltB(Store.acc 34570%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23896%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))])in Value.
 rewrite Left to_Zpos_ltB_eqn in Value.
 have[BoolType Bool]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.bool_mux choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 34568%num 34569%num _(H2)Value.
 exact(NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.pad_bool choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 34567%num 34568%num _ H3 BoolType Bool).
Qed.
Print Assumptions unsigned_value.
Theorem signed_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34642%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zext 63[::(to_Z(low 64(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) <? to_Z(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))%Z].
Proof.
 have LeftType:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have[RightType RightSize]:=immediate_type_width view.
 have H0:=equation view 5 lo_module_0_stmt_30534 Logic.eq_refl Logic.eq_refl.
 have H1:=equation view 6 lo_module_0_stmt_30535 Logic.eq_refl Logic.eq_refl.
 have H2:=equation view 7 lo_module_0_stmt_30536 Logic.eq_refl Logic.eq_refl.
 have H3:=equation view 8 lo_module_0_stmt_30537 Logic.eq_refl Logic.eq_refl.
 have H4:=equation view 9 lo_module_0_stmt_30538 Logic.eq_refl Logic.eq_refl.
 have H5:=equation view 10 lo_module_0_stmt_30539 Logic.eq_refl Logic.eq_refl.
 have[LTyp Left]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 34647%num 20102%num H0 LeftType.
 have LSize:size(Store.acc 34647%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite Left size_low.
 have[LCast LC]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.sint_cast choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 34646%num 34647%num H1 LTyp LSize.
 have RTyp:=RightType.
 have RSize:=RightSize.
 have[RCast RC]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.sint_cast choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 34645%num 23896%num H2 RTyp RSize.
 cbn[dut_add64_node_equation lo_module_0_stmt_30537]in H3.
 have[T Value]:=dut_add64_node_legacy_value choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ H3(Logic.eq_refl true).
 change(Store.acc 34644%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.ebinop_op(Bcomp Blt)(TE.vtyp 34646%num (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(TE.vtyp 34645%num (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(Store.acc 34646%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 34645%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 rewrite LCast RCast LC RC in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !sext0 in Value.
 change(Store.acc 34644%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_sbcmp Blt(Store.acc 34647%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23896%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 cbn[LoFirrtl.binop_sbcmp]in Value. rewrite LSize RSize maxnn subnn !sext0 in Value.
 change(Store.acc 34644%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::sltB(Store.acc 34647%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23896%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))])in Value.
 have Equal:size(Store.acc 34647%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=size(Store.acc 23896%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))by rewrite LSize RSize.
 rewrite(to_Z_sltB_eqn Equal)Left in Value.
 have[BoolType Bool]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.bool_mux choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 34643%num 34644%num _ H4 Value.
 exact(NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.pad_bool choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) 34642%num 34643%num _ H5 BoolType Bool).
Qed.
Print Assumptions signed_value.
End ReferenceImmediateComparisonActualArithmetic.
