From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DecoderPriorityWideningSemantics ReferenceImmediateMuxSemantics DUTRVCBitPatternTags DUTRVCBitwiseReadIndices DUTBitwiseDestinationControl.
Module DUTRVCDestinationTag.
Definition rows : seq(VarOrder.T*nat) := [::(50458%num,7);(50460%num,7);(50462%num,7);(50464%num,0);(50466%num,0);(50468%num,0);(50470%num,2);(50472%num,2);(50474%num,2);(50476%num,9);(50478%num,2);(50480%num,6);(50482%num,6);(50484%num,6);(50486%num,6);(50488%num,6);(50490%num,6);(50492%num,6);(50494%num,6);(50496%num,6);(50498%num,0);(50500%num,0);(50502%num,0);(50504%num,2);(50506%num,2);(50508%num,2);(50510%num,0);(50512%num,2);(50514%num,0);(50516%num,8);(50518%num,2);(50520%num,0);(50521%num,0)].
Theorem actual_priority {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp 50303%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 /\
 Store.acc 50303%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority rows(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have E32:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (86,121)50519%num ((@Emux VarOrder.T (@Eref VarOrder.T (50521%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Econst VarOrder.T (Fuint 1) [:: false])))(erefl _)(erefl true).
 have[T32 Raw]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 50519%num _ E32(erefl true).
 have Zero:Store.acc 50519%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 1 0.
 { rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Raw.
 cbn[LoFirrtl.type_of_fexpr]in Raw.
 destruct(is_zero(Store.acc 50521%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Raw. }
 have V32:low 4(Store.acc 50519%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 32 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite Zero. change(low 4(from_nat 1 0)=from_nat 4(if is_zero(Store.acc 50521%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then 0 else 0)). destruct(is_zero(Store.acc 50521%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity. }
 have S32:size(Store.acc 50519%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Zero size_from_nat.
 have E31:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (86,122)50517%num ((@Emux VarOrder.T (@Eref VarOrder.T (50520%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50519%num))))(erefl _)(erefl true).
 have[T31[S31 V31]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50517%num 50520%num 50519%num 1 1 1 [:: false] 4 0 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 32 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T32 S32(erefl _)V32 E31.
 change(low 4(Store.acc 50517%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 31 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V31.
 have E30:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (86,123)50515%num ((@Emux VarOrder.T (@Eref VarOrder.T (50518%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50517%num))))(erefl _)(erefl true).
 have[T30[S30 V30]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50515%num 50518%num 50517%num 1 2 2 [:: false; true] 4 2 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 31 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T31 S31(erefl _)V31 E30.
 change(low 4(Store.acc 50515%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 30 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V30.
 have E29:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (86,124)50513%num ((@Emux VarOrder.T (@Eref VarOrder.T (50516%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Eref VarOrder.T (50515%num))))(erefl _)(erefl true).
 have[T29[S29 V29]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50513%num 50516%num 50515%num 2 4 4 [:: false; false; false; true] 4 8 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 30 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T30 S30(erefl _)V30 E29.
 change(low 4(Store.acc 50513%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 29 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V29.
 have E28:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (86,125)50511%num ((@Emux VarOrder.T (@Eref VarOrder.T (50514%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50513%num))))(erefl _)(erefl true).
 have[T28[S28 V28]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50511%num 50514%num 50513%num 4 1 4 [:: false] 4 0 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 29 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T29 S29(erefl _)V29 E28.
 change(low 4(Store.acc 50511%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 28 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V28.
 have E27:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (86,126)50509%num ((@Emux VarOrder.T (@Eref VarOrder.T (50512%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50511%num))))(erefl _)(erefl true).
 have[T27[S27 V27]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50509%num 50512%num 50511%num 4 2 4 [:: false; true] 4 2 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 28 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T28 S28(erefl _)V28 E27.
 change(low 4(Store.acc 50509%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 27 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V27.
 have E26:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (86,127)50507%num ((@Emux VarOrder.T (@Eref VarOrder.T (50510%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50509%num))))(erefl _)(erefl true).
 have[T26[S26 V26]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50507%num 50510%num 50509%num 4 1 4 [:: false] 4 0 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 27 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T27 S27(erefl _)V27 E26.
 change(low 4(Store.acc 50507%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 26 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V26.
 have E25:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,0)50505%num ((@Emux VarOrder.T (@Eref VarOrder.T (50508%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50507%num))))(erefl _)(erefl true).
 have[T25[S25 V25]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50505%num 50508%num 50507%num 4 2 4 [:: false; true] 4 2 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 26 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T26 S26(erefl _)V26 E25.
 change(low 4(Store.acc 50505%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 25 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V25.
 have E24:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,1)50503%num ((@Emux VarOrder.T (@Eref VarOrder.T (50506%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50505%num))))(erefl _)(erefl true).
 have[T24[S24 V24]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50503%num 50506%num 50505%num 4 2 4 [:: false; true] 4 2 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 25 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T25 S25(erefl _)V25 E24.
 change(low 4(Store.acc 50503%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 24 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V24.
 have E23:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,2)50501%num ((@Emux VarOrder.T (@Eref VarOrder.T (50504%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50503%num))))(erefl _)(erefl true).
 have[T23[S23 V23]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50501%num 50504%num 50503%num 4 2 4 [:: false; true] 4 2 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 24 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T24 S24(erefl _)V24 E23.
 change(low 4(Store.acc 50501%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 23 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V23.
 have E22:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,3)50499%num ((@Emux VarOrder.T (@Eref VarOrder.T (50502%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50501%num))))(erefl _)(erefl true).
 have[T22[S22 V22]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50499%num 50502%num 50501%num 4 1 4 [:: false] 4 0 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 23 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T23 S23(erefl _)V23 E22.
 change(low 4(Store.acc 50499%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 22 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V22.
 have E21:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,4)50497%num ((@Emux VarOrder.T (@Eref VarOrder.T (50500%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50499%num))))(erefl _)(erefl true).
 have[T21[S21 V21]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50497%num 50500%num 50499%num 4 1 4 [:: false] 4 0 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 22 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T22 S22(erefl _)V22 E21.
 change(low 4(Store.acc 50497%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 21 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V21.
 have E20:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,5)50495%num ((@Emux VarOrder.T (@Eref VarOrder.T (50498%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50497%num))))(erefl _)(erefl true).
 have[T20[S20 V20]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50495%num 50498%num 50497%num 4 1 4 [:: false] 4 0 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 21 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T21 S21(erefl _)V21 E20.
 change(low 4(Store.acc 50495%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 20 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V20.
 have E19:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,6)50493%num ((@Emux VarOrder.T (@Eref VarOrder.T (50496%num)) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]) (@Eref VarOrder.T (50495%num))))(erefl _)(erefl true).
 have[T19[S19 V19]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50493%num 50496%num 50495%num 4 3 4 [:: false; true; true] 4 6 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 20 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T20 S20(erefl _)V20 E19.
 change(low 4(Store.acc 50493%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 19 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V19.
 have E18:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,7)50491%num ((@Emux VarOrder.T (@Eref VarOrder.T (50494%num)) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]) (@Eref VarOrder.T (50493%num))))(erefl _)(erefl true).
 have[T18[S18 V18]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50491%num 50494%num 50493%num 4 3 4 [:: false; true; true] 4 6 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 19 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T19 S19(erefl _)V19 E18.
 change(low 4(Store.acc 50491%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 18 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V18.
 have E17:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,8)50489%num ((@Emux VarOrder.T (@Eref VarOrder.T (50492%num)) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]) (@Eref VarOrder.T (50491%num))))(erefl _)(erefl true).
 have[T17[S17 V17]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50489%num 50492%num 50491%num 4 3 4 [:: false; true; true] 4 6 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 18 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T18 S18(erefl _)V18 E17.
 change(low 4(Store.acc 50489%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 17 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V17.
 have E16:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,9)50487%num ((@Emux VarOrder.T (@Eref VarOrder.T (50490%num)) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]) (@Eref VarOrder.T (50489%num))))(erefl _)(erefl true).
 have[T16[S16 V16]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50487%num 50490%num 50489%num 4 3 4 [:: false; true; true] 4 6 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 17 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T17 S17(erefl _)V17 E16.
 change(low 4(Store.acc 50487%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 16 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V16.
 have E15:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,10)50485%num ((@Emux VarOrder.T (@Eref VarOrder.T (50488%num)) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]) (@Eref VarOrder.T (50487%num))))(erefl _)(erefl true).
 have[T15[S15 V15]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50485%num 50488%num 50487%num 4 3 4 [:: false; true; true] 4 6 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 16 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T16 S16(erefl _)V16 E15.
 change(low 4(Store.acc 50485%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 15 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V15.
 have E14:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,11)50483%num ((@Emux VarOrder.T (@Eref VarOrder.T (50486%num)) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]) (@Eref VarOrder.T (50485%num))))(erefl _)(erefl true).
 have[T14[S14 V14]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50483%num 50486%num 50485%num 4 3 4 [:: false; true; true] 4 6 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 15 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T15 S15(erefl _)V15 E14.
 change(low 4(Store.acc 50483%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 14 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V14.
 have E13:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,12)50481%num ((@Emux VarOrder.T (@Eref VarOrder.T (50484%num)) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]) (@Eref VarOrder.T (50483%num))))(erefl _)(erefl true).
 have[T13[S13 V13]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50481%num 50484%num 50483%num 4 3 4 [:: false; true; true] 4 6 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 14 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T14 S14(erefl _)V14 E13.
 change(low 4(Store.acc 50481%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 13 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V13.
 have E12:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,13)50479%num ((@Emux VarOrder.T (@Eref VarOrder.T (50482%num)) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]) (@Eref VarOrder.T (50481%num))))(erefl _)(erefl true).
 have[T12[S12 V12]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50479%num 50482%num 50481%num 4 3 4 [:: false; true; true] 4 6 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 13 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T13 S13(erefl _)V13 E12.
 change(low 4(Store.acc 50479%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 12 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V12.
 have E11:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,14)50477%num ((@Emux VarOrder.T (@Eref VarOrder.T (50480%num)) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]) (@Eref VarOrder.T (50479%num))))(erefl _)(erefl true).
 have[T11[S11 V11]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50477%num 50480%num 50479%num 4 3 4 [:: false; true; true] 4 6 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 12 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T12 S12(erefl _)V12 E11.
 change(low 4(Store.acc 50477%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 11 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V11.
 have E10:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,15)50475%num ((@Emux VarOrder.T (@Eref VarOrder.T (50478%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50477%num))))(erefl _)(erefl true).
 have[T10[S10 V10]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50475%num 50478%num 50477%num 4 2 4 [:: false; true] 4 2 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 11 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T11 S11(erefl _)V11 E10.
 change(low 4(Store.acc 50475%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 10 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V10.
 have E9:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,16)50473%num ((@Emux VarOrder.T (@Eref VarOrder.T (50476%num)) (@Econst VarOrder.T (Fuint 4) [:: true; false; false; true]) (@Eref VarOrder.T (50475%num))))(erefl _)(erefl true).
 have[T9[S9 V9]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50473%num 50476%num 50475%num 4 4 4 [:: true; false; false; true] 4 9 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 10 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T10 S10(erefl _)V10 E9.
 change(low 4(Store.acc 50473%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 9 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V9.
 have E8:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,17)50471%num ((@Emux VarOrder.T (@Eref VarOrder.T (50474%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50473%num))))(erefl _)(erefl true).
 have[T8[S8 V8]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50471%num 50474%num 50473%num 4 2 4 [:: false; true] 4 2 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 9 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T9 S9(erefl _)V9 E8.
 change(low 4(Store.acc 50471%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 8 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V8.
 have E7:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,18)50469%num ((@Emux VarOrder.T (@Eref VarOrder.T (50472%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50471%num))))(erefl _)(erefl true).
 have[T7[S7 V7]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50469%num 50472%num 50471%num 4 2 4 [:: false; true] 4 2 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 8 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T8 S8(erefl _)V8 E7.
 change(low 4(Store.acc 50469%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 7 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V7.
 have E6:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,19)50467%num ((@Emux VarOrder.T (@Eref VarOrder.T (50470%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50469%num))))(erefl _)(erefl true).
 have[T6[S6 V6]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50467%num 50470%num 50469%num 4 2 4 [:: false; true] 4 2 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 7 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T7 S7(erefl _)V7 E6.
 change(low 4(Store.acc 50467%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 6 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V6.
 have E5:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,20)50465%num ((@Emux VarOrder.T (@Eref VarOrder.T (50468%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50467%num))))(erefl _)(erefl true).
 have[T5[S5 V5]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50465%num 50468%num 50467%num 4 1 4 [:: false] 4 0 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 6 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T6 S6(erefl _)V6 E5.
 change(low 4(Store.acc 50465%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 5 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V5.
 have E4:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,21)50463%num ((@Emux VarOrder.T (@Eref VarOrder.T (50466%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50465%num))))(erefl _)(erefl true).
 have[T4[S4 V4]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50463%num 50466%num 50465%num 4 1 4 [:: false] 4 0 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 5 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T5 S5(erefl _)V5 E4.
 change(low 4(Store.acc 50463%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 4 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V4.
 have E3:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,22)50461%num ((@Emux VarOrder.T (@Eref VarOrder.T (50464%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50463%num))))(erefl _)(erefl true).
 have[T3[S3 V3]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50461%num 50464%num 50463%num 4 1 4 [:: false] 4 0 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 4 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T4 S4(erefl _)V4 E3.
 change(low 4(Store.acc 50461%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 3 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V3.
 have E2:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,23)50459%num ((@Emux VarOrder.T (@Eref VarOrder.T (50462%num)) (@Econst VarOrder.T (Fuint 3) [:: true; true; true]) (@Eref VarOrder.T (50461%num))))(erefl _)(erefl true).
 have[T2[S2 V2]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50459%num 50462%num 50461%num 4 3 4 [:: true; true; true] 4 7 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 3 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T3 S3(erefl _)V3 E2.
 change(low 4(Store.acc 50459%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 2 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V2.
 have E1:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,24)50457%num ((@Emux VarOrder.T (@Eref VarOrder.T (50460%num)) (@Econst VarOrder.T (Fuint 3) [:: true; true; true]) (@Eref VarOrder.T (50459%num))))(erefl _)(erefl true).
 have[T1[S1 V1]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50457%num 50460%num 50459%num 4 3 4 [:: true; true; true] 4 7 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 2 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T2 S2(erefl _)V2 E1.
 change(low 4(Store.acc 50457%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 1 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V1.
 have E0:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (87,25)50303%num ((@Emux VarOrder.T (@Eref VarOrder.T (50458%num)) (@Econst VarOrder.T (Fuint 3) [:: true; true; true]) (@Eref VarOrder.T (50457%num))))(erefl _)(erefl true).
 have[T0[S0 V0]]:=DecoderPriorityWideningSemantics.DecoderPriorityWideningSemantics.mux_constant_reference_tag choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50303%num 50458%num 50457%num 4 3 4 [:: true; true; true] 4 7 (DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 1 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view))(erefl _)(erefl _)(erefl _)T1 S1(erefl _)V1 E0.
 change(low 4(Store.acc 50303%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4(DUTRVCPriorityTags.DUTRVCPriorityTags.priority(drop 0 rows)(ActualRegisterLane.ActualRegisterLane.lane_store view)))in V0.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ S0)in V0. exact(conj T0 V0).
Qed.
Definition empty_entry := DUTRVCMaskConditions.DUTRVCMaskConditions.Entry 0%num 0%num 0[::]0[::].
Definition entry_at i := nth empty_entry DUTRVCMaskConditions.DUTRVCMaskConditions.entries0 i.
Definition condition i := (nth (0%num,0) rows i).1.
Lemma condition_table i : i<33 ->condition i=DUTRVCMaskConditions.DUTRVCMaskConditions.condition_node(entry_at i).
Proof.
 intro Bound.
 destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];try discriminate Bound. all:reflexivity.
Qed.
Lemma match_table i word : i<33 ->DUTRVCMaskConditions.DUTRVCMaskConditions.matches(entry_at i)word=RVCInstructionPatterns.RVCInstructionPatterns.matches i word.
Proof.
 intro Bound. unfold DUTRVCMaskConditions.DUTRVCMaskConditions.matches,RVCInstructionPatterns.RVCInstructionPatterns.matches.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];try discriminate Bound. all:reflexivity.
Qed.
Lemma actual_condition {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)i : i<33 ->
 Store.acc(condition i)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::RVCInstructionPatterns.RVCInstructionPatterns.matches i(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 intro Bound.
 have Member:List.In(entry_at i)(DUTRVCMaskConditions.DUTRVCMaskConditions.entries false).
 { apply ReferenceAddPathTypeMembers.type_source_nth_member. exact Bound. }
 rewrite(condition_table i Bound)(DUTRVCInputConditions.DUTRVCInputConditions.actual_input_condition view false _ Member)(match_table i _ Bound). reflexivity.
Qed.
Lemma split_rows f : DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 rows=take(DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.rvc_row f)rows++(condition(DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.rvc_row f),6)::drop(DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.rvc_row f).+1 rows.
Proof. destruct f;vm_compute;intro Supported;try discriminate Supported;reflexivity. Qed.
Theorem selected_tag {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)f :
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.pattern(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 50303%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4 6.
Proof.
 intros Supported Pattern.
 have[Bound _]:=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.pattern_metadata f Supported.
 have Guard:=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.source_pattern_guard view f Supported Pattern.
 have Conditions:forall i,i<DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.rvc_row f ->is_zero(Store.acc(condition i)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { intros i Earlier. have No:=RVCInstructionPatterns.RVCInstructionPatterns.earlier_false _ i _ Bound Earlier Guard.
   rewrite(actual_condition view i (ltn_trans Earlier Bound))(negbTE No). reflexivity. }
 have Prefix:List.Forall(fun row:VarOrder.T*nat=>is_zero(Store.acc row.1(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.rvc_row f)rows).
 { destruct f;try discriminate Supported.
 - apply List.Forall_cons;[exact(Conditions 0(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 1(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 2(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 3(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 4(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 5(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 6(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 7(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 8(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 9(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 10(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 11(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 12(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 13(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 14(erefl true))|].
   constructor.
 - apply List.Forall_cons;[exact(Conditions 0(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 1(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 2(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 3(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 4(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 5(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 6(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 7(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 8(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 9(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 10(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 11(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 12(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 13(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 14(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 15(erefl true))|].
   constructor.
 - apply List.Forall_cons;[exact(Conditions 0(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 1(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 2(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 3(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 4(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 5(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 6(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 7(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 8(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 9(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 10(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 11(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 12(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 13(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 14(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 15(erefl true))|].
   apply List.Forall_cons;[exact(Conditions 16(erefl true))|].
   constructor.
 }
 have Active:is_zero(Store.acc(condition(DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.rvc_row f))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { move/andP:Guard=>[Match _]. rewrite(actual_condition view _ Bound)Match. reflexivity. }
 rewrite(proj2(actual_priority view)).
 change(from_nat 4(DUTInstructionClassPriority.DUTInstructionClassPriority.priority rows(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 4 6).
 rewrite(split_rows f Supported)(DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.first_class _ (condition(DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.rvc_row f),6) _ _ Prefix Active). reflexivity.
Qed.
Print Assumptions selected_tag.
End DUTRVCDestinationTag.
