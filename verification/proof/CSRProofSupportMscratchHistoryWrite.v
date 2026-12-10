From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MscratchWritableTypes MscratchTypeCertificatesFast MscratchWidthHistoryOptimized MscratchWriteHold ParameterizedRFTransitionCone MscratchMaskedData MscratchJointEffectHistory.
Module CSRProofSupportMscratchHistoryWrite.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Theorem history_width choices k states tokens origin events :
 MscratchJointEffectHistory.MscratchJointEffectHistory.history choices k states tokens origin events ->
 MscratchWidthHistoryOptimized.MscratchWidthHistoryOptimized.invariant (LoFormalExpr.LoFormalExpr.Cycle k) states.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens origin events v0 v1 History IH Evaluate].
 - exact (MscratchWidthHistoryOptimized.MscratchWidthHistoryOptimized.step choices LoFormalExpr.LoFormalExpr.Initial k initial inputs states
   (MscratchWidthHistoryOptimized.MscratchWidthHistoryOptimized.initialize choices initial_inputs initial Initialize) Evaluate).
 - exact (MscratchWidthHistoryOptimized.MscratchWidthHistoryOptimized.step choices (LoFormalExpr.LoFormalExpr.Cycle k) k.+1 s0 i1 s1 IH Evaluate).
Qed.
Lemma actual_old_width choices k states tokens origin events previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states) :
 MscratchJointEffectHistory.MscratchJointEffectHistory.history choices k states tokens origin events ->
 size(Store.acc 41899%num (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 64.
Proof.
 intro History. have [state [Root [Width _]]]:=history_width choices k states tokens origin events History.
 rewrite (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) in Root. have Same:=Some_inj Root. by subst state.
Qed.
Lemma masked_from_width {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 size(Store.acc 41899%num (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 64 ->
 Store.acc 43833%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 43706%num (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 intros OldWidth.
 have [DataType [MaskedType [MaskType OldType]]] := NutProof.MscratchWritableTypes.MscratchWritableTypes.writable_types view.
 have DataWidth := MscratchMaskedData.MscratchMaskedData.wdata_width view.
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
rewrite (MscratchMaskedData.MscratchMaskedData.and_value _ _ _ _ DataType MaskType) V43838 in V43836.
have DataMask := andB1 (Store.acc (43706%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite DataWidth in DataMask.
rewrite DataMask (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ DataWidth) in V43836.
cbn [LoFirrtl.type_of_fexpr] in T43835,V43835.
rewrite OldType T43837 in T43835,V43835.
rewrite (MscratchMaskedData.MscratchMaskedData.and_value _ _ _ _ OldType T43837) V43837 in V43835.
have OldZero := andB0 (Store.acc (41899%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite OldWidth in OldZero.
rewrite OldZero (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 64)) in V43835.
cbn [LoFirrtl.type_of_fexpr] in V43833.
rewrite T43836 T43835 in V43833.
rewrite (MscratchMaskedData.MscratchMaskedData.or_value _ _ _ _ T43836 T43835) V43836 V43835 in V43833.
have DataZero := orB0 (Store.acc (43706%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite DataWidth in DataZero.
rewrite DataZero (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ DataWidth) in V43833. exact V43833.
Qed.
Theorem actual_write choices k states tokens origin events previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states) :
 MscratchJointEffectHistory.MscratchJointEffectHistory.history choices k states tokens origin events ->
 is_zero(Store.acc 41544%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 43834%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 41899%num (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 Store.acc 43706%num (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 intros History Reset Active.
 rewrite (MscratchWriteHold.MscratchWriteHold.write view Reset Active)
 (masked_from_width view (actual_old_width choices k states tokens origin events previous inputs view History)).
 exact (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (MscratchMaskedData.MscratchMaskedData.wdata_width view)).
Qed.
Print Assumptions history_width.
Print Assumptions masked_from_width.
Print Assumptions actual_write.
End CSRProofSupportMscratchHistoryWrite.
