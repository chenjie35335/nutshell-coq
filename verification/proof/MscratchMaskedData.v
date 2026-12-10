From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MscratchWritableTypes MscratchTypeCertificatesFast MscratchWidthHistoryOptimized MscratchWriteHold ParameterizedRFTransitionCone LoExpressionFacts.
Module MscratchMaskedData.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma and_value left right store te : TE.vtyp left te = Fuint 64 -> TE.vtyp right te = Fuint 64 ->
 LoCircuit.LoCircuit.value (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T left) (@Eref VarOrder.T right)) store te = andB (Store.acc left store) (Store.acc right store).
Proof.
 move=> LT RT. rewrite NutProof.LoExpressionFacts.value_binary. cbn [LoFirrtl.type_of_fexpr].
 rewrite LT RT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
 change (andB (zext 0 (Store.acc left store)) (zext 0 (Store.acc right store)) = andB (Store.acc left store) (Store.acc right store)).
 by rewrite !zext0.
Qed.
Lemma or_value left right store te : TE.vtyp left te = Fuint 64 -> TE.vtyp right te = Fuint 64 ->
 LoCircuit.LoCircuit.value (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T left) (@Eref VarOrder.T right)) store te = orB (Store.acc left store) (Store.acc right store).
Proof.
 move=> LT RT. rewrite NutProof.LoExpressionFacts.value_binary. cbn [LoFirrtl.type_of_fexpr].
 rewrite LT RT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
 change (orB (zext 0 (Store.acc left store)) (zext 0 (Store.acc right store)) = orB (Store.acc left store) (Store.acc right store)).
 by rewrite !zext0.
Qed.
Lemma member_word : List.In lo_module_0_stmt_19295 NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.statements.
Proof. unfold NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.statements. do 212! right. left. reflexivity. Qed.
Lemma wdata_width {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : size (Store.acc (43706%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = 64.
Proof.
 have [DataType _] := NutProof.MscratchWritableTypes.MscratchWritableTypes.writable_types view.
 have [Typ [word [Formal Saved]]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43706%num) _ (NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.pending _ member_word).
 rewrite -Typ DataType in Saved. by rewrite Saved NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Lemma masked_from_run {choices inputs result phase previous sample}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample (LoCircuit.LoCircuit.final_state result)) :
 generated_lo_run choices inputs = Some result ->
 Store.acc (43833%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (43706%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Run.
 have [DataType [MaskedType [MaskType OldType]]] := NutProof.MscratchWritableTypes.MscratchWritableTypes.writable_types view.
 have DataWidth := wdata_width view.
 have [state [Root [OldWidth _]]] := NutProof.MscratchWidthHistoryOptimized.MscratchWidthHistoryOptimized.run_width choices inputs result Run.
 rewrite (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view) in Root. have Same := Some_inj Root. rewrite -Same in OldWidth.
have M43838 : List.In lo_module_0_stmt_19084 NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.statements.
{ unfold NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.statements. do 213! right. left. reflexivity. }
have N43838 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43838%num) _ (NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.pending _ M43838).
have [T43838 V43838] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (43838%num) _ N43838 Logic.eq_refl.
have M43837 : List.In lo_module_0_stmt_19569 NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.statements.
{ unfold NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.statements. do 215! right. left. reflexivity. }
have N43837 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43837%num) _ (NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.pending _ M43837).
have [T43837 V43837] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (43837%num) _ N43837 Logic.eq_refl.
have M43836 : List.In lo_module_0_stmt_19568 NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.statements.
{ unfold NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.statements. do 214! right. left. reflexivity. }
have N43836 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43836%num) _ (NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.pending _ M43836).
have [T43836 V43836] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (43836%num) _ N43836 Logic.eq_refl.
have M43835 : List.In lo_module_0_stmt_19570 NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.statements.
{ unfold NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.statements. do 216! right. left. reflexivity. }
have N43835 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43835%num) _ (NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.pending _ M43835).
have [T43835 V43835] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (43835%num) _ N43835 Logic.eq_refl.
have M43833 : List.In lo_module_0_stmt_19571 NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.statements.
{ unfold NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.statements. do 217! right. left. reflexivity. }
have N43833 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43833%num) _ (NutProof.MscratchTypeCertificatesFast.MscratchTypeCertificatesFast.pending _ M43833).
have [T43833 V43833] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (43833%num) _ N43833 Logic.eq_refl.
change (Store.acc (43838%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 64) (ones 64)) in V43838.
rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_ones 64)) in V43838.
cbn [LoFirrtl.type_of_fexpr] in T43837,V43837.
rewrite MaskType in T43837,V43837.
change (Store.acc (43837%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 64) (invB (Store.acc (43838%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in V43837.
rewrite V43838 invB_ones (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 64)) in V43837.
cbn [LoFirrtl.type_of_fexpr] in T43836,V43836.
rewrite DataType MaskType in T43836,V43836.
rewrite (and_value _ _ _ _ DataType MaskType) V43838 in V43836.
have DataMask := andB1 (Store.acc (43706%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite DataWidth in DataMask.
rewrite DataMask (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ DataWidth) in V43836.
cbn [LoFirrtl.type_of_fexpr] in T43835,V43835.
rewrite OldType T43837 in T43835,V43835.
rewrite (and_value _ _ _ _ OldType T43837) V43837 in V43835.
have OldZero := andB0 (Store.acc (41899%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite OldWidth in OldZero.
rewrite OldZero (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 64)) in V43835.
cbn [LoFirrtl.type_of_fexpr] in V43833.
rewrite T43836 T43835 in V43833.
rewrite (or_value _ _ _ _ T43836 T43835) V43836 V43835 in V43833.
have DataZero := orB0 (Store.acc (43706%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite DataWidth in DataZero.
rewrite DataZero (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ DataWidth) in V43833. exact V43833.
Qed.
Theorem write_from_run {choices inputs result phase previous sample}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample (LoCircuit.LoCircuit.final_state result)) :
 generated_lo_run choices inputs = Some result ->
 is_zero (Store.acc (41544%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = true ->
 is_zero (Store.acc (43834%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = false ->
 Store.acc (41899%num) (LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = Store.acc (43706%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Run Reset Write. rewrite (NutProof.MscratchWriteHold.MscratchWriteHold.write view Reset Write) (masked_from_run view Run).
 exact (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (wdata_width view)).
Qed.
Print Assumptions masked_from_run.
Print Assumptions write_from_run.
End MscratchMaskedData.
