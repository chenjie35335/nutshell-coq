From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMscratchCertificates ReferenceMscratchTypes ReferenceMscratchBranches MscratchMaskedData ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module ReferenceMscratchWritableValues.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma csrrci_full_mask {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (15800%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (15509%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
have T15806 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (15806%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; left; reflexivity).
have T15805 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (15805%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 1! right; left; reflexivity).
have T15803 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (15803%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 2! right; left; reflexivity).
have T15804 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (15804%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 3! right; left; reflexivity).
have T15802 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (15802%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 4! right; left; reflexivity).
have T15800 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (15800%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 5! right; left; reflexivity).
have T14660 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (14660%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 67! right; left; reflexivity).
have T15509 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (15509%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 68! right; left; reflexivity).
have W14660 := NutProof.ReferenceMscratchBranches.ReferenceMscratchBranches.selected_width view (14660%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 67! right; left; reflexivity).
have W15509 := NutProof.ReferenceMscratchBranches.ReferenceMscratchBranches.selected_width view (15509%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 68! right; left; reflexivity).
have M15806 : List.In lo_module_0_stmt_50638 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. left. reflexivity. }
have N15806 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (15806%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M15806).
have [_ V15806] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (15806%num) _ N15806 Logic.eq_refl.
have M15805 : List.In lo_module_0_stmt_50639 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 1! right. left. reflexivity. }
have N15805 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (15805%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M15805).
have [_ V15805] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (15805%num) _ N15805 Logic.eq_refl.
have M15803 : List.In lo_module_0_stmt_50640 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 2! right. left. reflexivity. }
have N15803 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (15803%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M15803).
have [_ V15803] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (15803%num) _ N15803 Logic.eq_refl.
have M15804 : List.In lo_module_0_stmt_50641 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 3! right. left. reflexivity. }
have N15804 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (15804%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M15804).
have [_ V15804] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (15804%num) _ N15804 Logic.eq_refl.
have M15802 : List.In lo_module_0_stmt_50642 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 4! right. left. reflexivity. }
have N15802 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (15802%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M15802).
have [_ V15802] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (15802%num) _ N15802 Logic.eq_refl.
have M15800 : List.In lo_module_0_stmt_50643 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 5! right. left. reflexivity. }
have N15800 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (15800%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M15800).
have [_ V15800] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (15800%num) _ N15800 Logic.eq_refl.
change (Store.acc (15806%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 64) (ones 64)) in V15806.
rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_ones 64)) in V15806.
change (Store.acc (15804%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 64) (ones 64)) in V15804.
rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_ones 64)) in V15804.
cbn [LoFirrtl.type_of_fexpr] in V15805. rewrite T15806 in V15805.
change (Store.acc (15805%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 64) (invB (Store.acc (15806%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in V15805.
rewrite V15806 invB_ones (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 64)) in V15805.
cbn [LoFirrtl.type_of_fexpr] in V15803. rewrite T14660 T15805 in V15803.
rewrite (NutProof.MscratchMaskedData.MscratchMaskedData.and_value _ _ _ _ T14660 T15805) V15805 in V15803.
have OldZero := andB0 (Store.acc (14660%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite W14660 in OldZero.
rewrite OldZero (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 64)) in V15803.
cbn [LoFirrtl.type_of_fexpr] in V15802. rewrite T15509 T15804 in V15802.
rewrite (NutProof.MscratchMaskedData.MscratchMaskedData.and_value _ _ _ _ T15509 T15804) V15804 in V15802.
have DataMask := andB1 (Store.acc (15509%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite W15509 in DataMask.
rewrite DataMask (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ W15509) in V15802.
cbn [LoFirrtl.type_of_fexpr] in V15800. rewrite T15803 T15802 in V15800.
rewrite (NutProof.MscratchMaskedData.MscratchMaskedData.or_value _ _ _ _ T15803 T15802) V15803 V15802 in V15800.
have ZeroData := or0B (Store.acc (15509%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite W15509 in ZeroData.
rewrite ZeroData (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ W15509) in V15800. exact V15800.
Qed.
Print Assumptions csrrci_full_mask.
Theorem csrrci_writes_value {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 let store := NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view in
 is_zero (Store.acc (9772%num) store) = false ->
 is_zero (Store.acc (15276%num) store) = false ->
 is_zero (Store.acc (15395%num) store) = false ->
 is_zero (Store.acc (15453%num) store) = false ->
 is_zero (Store.acc (15479%num) store) = false ->
 is_zero (Store.acc (15801%num) store) = false ->
 Store.acc (9834%num) store = Store.acc (15509%num) store.
Proof.
 cbn zeta. move=> Valid Family G1 G2 G3 Address.
 rewrite (NutProof.ReferenceMscratchBranches.ReferenceMscratchBranches.csrrci_selected view Valid Family G1 G2 G3 Address).
 exact (csrrci_full_mask view).
Qed.
Print Assumptions csrrci_writes_value.
End ReferenceMscratchWritableValues.
