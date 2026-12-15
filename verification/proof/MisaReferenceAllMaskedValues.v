From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require MisaReferenceNext MisaReferenceNextBindings ParameterizedRFTransitionCone.
Module MisaReferenceAllMaskedValues.









Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem masked_csrrw_raw {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (20545%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (20550%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 pose te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Tdata:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (20550%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 4 right;left;reflexivity). have Treg:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (14662%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 67 right;left;reflexivity).
 have T17762:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (20552%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 0 right;left;reflexivity).
 have T17758:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (20547%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 5 right;left;reflexivity).
 have T17761:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (20551%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 1 right;left;reflexivity).
 have T17759:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (20548%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 2 right;left;reflexivity).
 have T17756:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (20545%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 6 right;left;reflexivity).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.source_nodes NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.pending.
 have Get:=proj1 (List.Forall_forall _ _) Facts.
 have N17762:=Get lo_module_0_stmt_45903 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 0 right;left;reflexivity).
 have [_ E17762]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (20552%num) _ N17762 Logic.eq_refl.
 have T17760:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (20549%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 3 right;left;reflexivity).
 have N17760:=Get lo_module_0_stmt_45906 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 3 right;left;reflexivity).
 have [_ E17760]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (20549%num) _ N17760 Logic.eq_refl.
 change (Store.acc (20549%num) store=ones 64) in E17760.
 have N17758:=Get lo_module_0_stmt_45908 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 5 right;left;reflexivity).
 have [_ E17758]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (20547%num) _ N17758 Logic.eq_refl.
 have N17761:=Get lo_module_0_stmt_45904 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 1 right;left;reflexivity).
 have [_ E17761]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (20551%num) _ N17761 Logic.eq_refl.
 have N17759:=Get lo_module_0_stmt_45905 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 2 right;left;reflexivity).
 have [_ E17759]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (20548%num) _ N17759 Logic.eq_refl.
 have N17756:=Get lo_module_0_stmt_45909 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 6 right;left;reflexivity).
 have [_ E17756]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (20545%num) _ N17756 Logic.eq_refl.
 change (Store.acc (20552%num) store=ones 64) in E17762.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17758. rewrite Tdata T17760 in E17758.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.and_value _ _ _ _ Tdata T17760) E17760 NutProof.MscratchReadMath.MscratchReadMath.fit_and_ones in E17758.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17761. rewrite T17762 in E17761.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.not_value _ _ _ T17762) E17762 invB_ones (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 64)) in E17761.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17759. rewrite Treg T17761 in E17759.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.and_value _ _ _ _ Treg T17761) E17761 in E17759.
 have Zero:is_zero (Store.acc (20548%num) store)=true.
 { rewrite E17759. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_and_right. exact (zeros_is_zero 64). }
 have Width:size (Store.acc (20548%num) store)= 64 by rewrite E17759 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Cleared:Store.acc (20548%num) store=zeros 64 by rewrite (is_zero_zeros Zero) Width.
 have W17758:size (Store.acc (20547%num) store)= 64 by rewrite E17758 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17756. rewrite T17758 T17759 in E17756.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T17759 T17758) Cleared (NutProof.MscratchWDataMath.MscratchWDataMath.or_zero_left _ W17758) E17758 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in E17756.
 exact E17756.
Qed.
Theorem masked_csrrw {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 20545%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 20550%num (@Eref VarOrder.T 20102%num) ltac:(apply NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.pending;unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 4 right;left;reflexivity).
 have[_ Alias]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Node Logic.eq_refl.
 have Typ:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view 20102%num ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 73 right;left;reflexivity).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Alias. cbn[LoFirrtl.type_of_fexpr]in Alias. rewrite Typ in Alias.
 by rewrite(masked_csrrw_raw view)Alias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.

Theorem masked_csrrs {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (19641%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (19224%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 pose te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Tdata:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (19224%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 72 right;left;reflexivity). have Treg:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (14662%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 67 right;left;reflexivity).
 have T17762:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (19647%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 11 right;left;reflexivity).
 have T17758:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (19643%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 15 right;left;reflexivity).
 have T17761:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (19646%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 12 right;left;reflexivity).
 have T17759:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (19644%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 13 right;left;reflexivity).
 have T17756:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (19641%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 16 right;left;reflexivity).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.source_nodes NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.pending.
 have Get:=proj1 (List.Forall_forall _ _) Facts.
 have N17762:=Get lo_module_0_stmt_46825 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 11 right;left;reflexivity).
 have [_ E17762]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (19647%num) _ N17762 Logic.eq_refl.
 have T17760:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (19645%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 14 right;left;reflexivity).
 have N17760:=Get lo_module_0_stmt_46828 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 14 right;left;reflexivity).
 have [_ E17760]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (19645%num) _ N17760 Logic.eq_refl.
 change (Store.acc (19645%num) store=ones 64) in E17760.
 have N17758:=Get lo_module_0_stmt_46829 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 15 right;left;reflexivity).
 have [_ E17758]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (19643%num) _ N17758 Logic.eq_refl.
 have N17761:=Get lo_module_0_stmt_46826 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 12 right;left;reflexivity).
 have [_ E17761]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (19646%num) _ N17761 Logic.eq_refl.
 have N17759:=Get lo_module_0_stmt_46827 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 13 right;left;reflexivity).
 have [_ E17759]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (19644%num) _ N17759 Logic.eq_refl.
 have N17756:=Get lo_module_0_stmt_46830 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 16 right;left;reflexivity).
 have [_ E17756]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (19641%num) _ N17756 Logic.eq_refl.
 change (Store.acc (19647%num) store=ones 64) in E17762.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17758. rewrite Tdata T17760 in E17758.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.and_value _ _ _ _ Tdata T17760) E17760 NutProof.MscratchReadMath.MscratchReadMath.fit_and_ones in E17758.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17761. rewrite T17762 in E17761.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.not_value _ _ _ T17762) E17762 invB_ones (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 64)) in E17761.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17759. rewrite Treg T17761 in E17759.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.and_value _ _ _ _ Treg T17761) E17761 in E17759.
 have Zero:is_zero (Store.acc (19644%num) store)=true.
 { rewrite E17759. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_and_right. exact (zeros_is_zero 64). }
 have Width:size (Store.acc (19644%num) store)= 64 by rewrite E17759 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Cleared:Store.acc (19644%num) store=zeros 64 by rewrite (is_zero_zeros Zero) Width.
 have W17758:size (Store.acc (19643%num) store)= 64 by rewrite E17758 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17756. rewrite T17758 T17759 in E17756.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T17759 T17758) Cleared (NutProof.MscratchWDataMath.MscratchWDataMath.or_zero_left _ W17758) E17758 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in E17756.
 exact E17756.
Qed.

Theorem masked_csrrc {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (18715%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (18298%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 pose te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Tdata:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (18298%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 71 right;left;reflexivity). have Treg:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (14662%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 67 right;left;reflexivity).
 have T17762:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (18721%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 22 right;left;reflexivity).
 have T17758:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (18717%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 26 right;left;reflexivity).
 have T17761:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (18720%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 23 right;left;reflexivity).
 have T17759:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (18718%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 24 right;left;reflexivity).
 have T17756:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (18715%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 27 right;left;reflexivity).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.source_nodes NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.pending.
 have Get:=proj1 (List.Forall_forall _ _) Facts.
 have N17762:=Get lo_module_0_stmt_47744 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 22 right;left;reflexivity).
 have [_ E17762]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (18721%num) _ N17762 Logic.eq_refl.
 have T17760:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (18719%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 25 right;left;reflexivity).
 have N17760:=Get lo_module_0_stmt_47747 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 25 right;left;reflexivity).
 have [_ E17760]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (18719%num) _ N17760 Logic.eq_refl.
 change (Store.acc (18719%num) store=ones 64) in E17760.
 have N17758:=Get lo_module_0_stmt_47748 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 26 right;left;reflexivity).
 have [_ E17758]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (18717%num) _ N17758 Logic.eq_refl.
 have N17761:=Get lo_module_0_stmt_47745 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 23 right;left;reflexivity).
 have [_ E17761]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (18720%num) _ N17761 Logic.eq_refl.
 have N17759:=Get lo_module_0_stmt_47746 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 24 right;left;reflexivity).
 have [_ E17759]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (18718%num) _ N17759 Logic.eq_refl.
 have N17756:=Get lo_module_0_stmt_47749 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 27 right;left;reflexivity).
 have [_ E17756]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (18715%num) _ N17756 Logic.eq_refl.
 change (Store.acc (18721%num) store=ones 64) in E17762.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17758. rewrite Tdata T17760 in E17758.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.and_value _ _ _ _ Tdata T17760) E17760 NutProof.MscratchReadMath.MscratchReadMath.fit_and_ones in E17758.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17761. rewrite T17762 in E17761.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.not_value _ _ _ T17762) E17762 invB_ones (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 64)) in E17761.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17759. rewrite Treg T17761 in E17759.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.and_value _ _ _ _ Treg T17761) E17761 in E17759.
 have Zero:is_zero (Store.acc (18718%num) store)=true.
 { rewrite E17759. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_and_right. exact (zeros_is_zero 64). }
 have Width:size (Store.acc (18718%num) store)= 64 by rewrite E17759 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Cleared:Store.acc (18718%num) store=zeros 64 by rewrite (is_zero_zeros Zero) Width.
 have W17758:size (Store.acc (18717%num) store)= 64 by rewrite E17758 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17756. rewrite T17758 T17759 in E17756.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T17759 T17758) Cleared (NutProof.MscratchWDataMath.MscratchWDataMath.or_zero_left _ W17758) E17758 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in E17756.
 exact E17756.
Qed.

Theorem masked_csrrwi {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 17756%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 17339%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof. exact(NutProof.MisaReferenceNext.MisaReferenceNext.masked_value view). Qed.

Theorem masked_csrrsi {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (16856%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (16439%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 pose te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Tdata:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (16439%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 69 right;left;reflexivity). have Treg:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (14662%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 67 right;left;reflexivity).
 have T17762:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (16862%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 43 right;left;reflexivity).
 have T17758:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (16858%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 47 right;left;reflexivity).
 have T17761:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (16861%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 44 right;left;reflexivity).
 have T17759:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (16859%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 45 right;left;reflexivity).
 have T17756:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (16856%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 48 right;left;reflexivity).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.source_nodes NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.pending.
 have Get:=proj1 (List.Forall_forall _ _) Facts.
 have N17762:=Get lo_module_0_stmt_49590 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 44 right;left;reflexivity).
 have [_ E17762]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (16862%num) _ N17762 Logic.eq_refl.
 have T17760:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (16860%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 46 right;left;reflexivity).
 have N17760:=Get lo_module_0_stmt_49593 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 47 right;left;reflexivity).
 have [_ E17760]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (16860%num) _ N17760 Logic.eq_refl.
 change (Store.acc (16860%num) store=ones 64) in E17760.
 have N17758:=Get lo_module_0_stmt_49594 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 48 right;left;reflexivity).
 have [_ E17758]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (16858%num) _ N17758 Logic.eq_refl.
 have N17761:=Get lo_module_0_stmt_49591 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 45 right;left;reflexivity).
 have [_ E17761]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (16861%num) _ N17761 Logic.eq_refl.
 have N17759:=Get lo_module_0_stmt_49592 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 46 right;left;reflexivity).
 have [_ E17759]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (16859%num) _ N17759 Logic.eq_refl.
 have N17756:=Get lo_module_0_stmt_49595 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 49 right;left;reflexivity).
 have [_ E17756]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (16856%num) _ N17756 Logic.eq_refl.
 change (Store.acc (16862%num) store=ones 64) in E17762.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17758. rewrite Tdata T17760 in E17758.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.and_value _ _ _ _ Tdata T17760) E17760 NutProof.MscratchReadMath.MscratchReadMath.fit_and_ones in E17758.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17761. rewrite T17762 in E17761.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.not_value _ _ _ T17762) E17762 invB_ones (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 64)) in E17761.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17759. rewrite Treg T17761 in E17759.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.and_value _ _ _ _ Treg T17761) E17761 in E17759.
 have Zero:is_zero (Store.acc (16859%num) store)=true.
 { rewrite E17759. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_and_right. exact (zeros_is_zero 64). }
 have Width:size (Store.acc (16859%num) store)= 64 by rewrite E17759 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Cleared:Store.acc (16859%num) store=zeros 64 by rewrite (is_zero_zeros Zero) Width.
 have W17758:size (Store.acc (16858%num) store)= 64 by rewrite E17758 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17756. rewrite T17758 T17759 in E17756.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T17759 T17758) Cleared (NutProof.MscratchWDataMath.MscratchWDataMath.or_zero_left _ W17758) E17758 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in E17756.
 exact E17756.
Qed.

Theorem masked_csrrci {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (15927%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (15509%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 pose te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Tdata:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (15509%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 68 right;left;reflexivity). have Treg:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (14662%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 67 right;left;reflexivity).
 have T17762:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (15933%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 54 right;left;reflexivity).
 have T17758:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (15929%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 58 right;left;reflexivity).
 have T17761:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (15932%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 55 right;left;reflexivity).
 have T17759:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (15930%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 56 right;left;reflexivity).
 have T17756:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (15927%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 59 right;left;reflexivity).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.source_nodes NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.pending.
 have Get:=proj1 (List.Forall_forall _ _) Facts.
 have N17762:=Get lo_module_0_stmt_50509 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 55 right;left;reflexivity).
 have [_ E17762]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (15933%num) _ N17762 Logic.eq_refl.
 have T17760:=NutProof.MisaReferenceNext.MisaReferenceNext.actual_type64 view (15931%num) ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.targets64;do 57 right;left;reflexivity).
 have N17760:=Get lo_module_0_stmt_50512 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 58 right;left;reflexivity).
 have [_ E17760]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (15931%num) _ N17760 Logic.eq_refl.
 change (Store.acc (15931%num) store=ones 64) in E17760.
 have N17758:=Get lo_module_0_stmt_50513 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 59 right;left;reflexivity).
 have [_ E17758]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (15929%num) _ N17758 Logic.eq_refl.
 have N17761:=Get lo_module_0_stmt_50510 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 56 right;left;reflexivity).
 have [_ E17761]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (15932%num) _ N17761 Logic.eq_refl.
 have N17759:=Get lo_module_0_stmt_50511 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 57 right;left;reflexivity).
 have [_ E17759]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (15930%num) _ N17759 Logic.eq_refl.
 have N17756:=Get lo_module_0_stmt_50514 ltac:(unfold NutProof.MisaReferenceNextBindings.MisaReferenceNextBindings.statements;do 60 right;left;reflexivity).
 have [_ E17756]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (15927%num) _ N17756 Logic.eq_refl.
 change (Store.acc (15933%num) store=ones 64) in E17762.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17758. rewrite Tdata T17760 in E17758.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.and_value _ _ _ _ Tdata T17760) E17760 NutProof.MscratchReadMath.MscratchReadMath.fit_and_ones in E17758.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17761. rewrite T17762 in E17761.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.not_value _ _ _ T17762) E17762 invB_ones (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 64)) in E17761.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17759. rewrite Treg T17761 in E17759.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.and_value _ _ _ _ Treg T17761) E17761 in E17759.
 have Zero:is_zero (Store.acc (15930%num) store)=true.
 { rewrite E17759. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_and_right. exact (zeros_is_zero 64). }
 have Width:size (Store.acc (15930%num) store)= 64 by rewrite E17759 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Cleared:Store.acc (15930%num) store=zeros 64 by rewrite (is_zero_zeros Zero) Width.
 have W17758:size (Store.acc (15929%num) store)= 64 by rewrite E17758 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17756. rewrite T17758 T17759 in E17756.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T17759 T17758) Cleared (NutProof.MscratchWDataMath.MscratchWDataMath.or_zero_left _ W17758) E17758 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in E17756.
 exact E17756.
Qed.
End MisaReferenceAllMaskedValues.
