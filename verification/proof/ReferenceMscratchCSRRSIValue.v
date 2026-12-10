From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMscratchCertificates ReferenceMscratchTypes ReferenceMscratchBranches MscratchMaskedData ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module ReferenceMscratchCSRRSIValue.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma csrrsi_full_mask {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (16729%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (16439%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
have T16735 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (16735%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 6! right; left; reflexivity).
have T16734 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (16734%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 7! right; left; reflexivity).
have T16732 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (16732%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 8! right; left; reflexivity).
have T16733 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (16733%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 9! right; left; reflexivity).
have T16731 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (16731%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 10! right; left; reflexivity).
have T16729 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (16729%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 11! right; left; reflexivity).
have T14660 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (14660%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 67! right; left; reflexivity).
have T16439 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (16439%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 69! right; left; reflexivity).
have W14660 := NutProof.ReferenceMscratchBranches.ReferenceMscratchBranches.selected_width view (14660%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 67! right; left; reflexivity).
have W16439 := NutProof.ReferenceMscratchBranches.ReferenceMscratchBranches.selected_width view (16439%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 69! right; left; reflexivity).
have M16735 : List.In lo_module_0_stmt_49719 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 6! right. left. reflexivity. }
have N16735 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (16735%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M16735).
have [_ V16735] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (16735%num) _ N16735 Logic.eq_refl.
have M16734 : List.In lo_module_0_stmt_49720 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 7! right. left. reflexivity. }
have N16734 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (16734%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M16734).
have [_ V16734] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (16734%num) _ N16734 Logic.eq_refl.
have M16732 : List.In lo_module_0_stmt_49721 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 8! right. left. reflexivity. }
have N16732 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (16732%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M16732).
have [_ V16732] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (16732%num) _ N16732 Logic.eq_refl.
have M16733 : List.In lo_module_0_stmt_49722 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 9! right. left. reflexivity. }
have N16733 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (16733%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M16733).
have [_ V16733] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (16733%num) _ N16733 Logic.eq_refl.
have M16731 : List.In lo_module_0_stmt_49723 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 10! right. left. reflexivity. }
have N16731 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (16731%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M16731).
have [_ V16731] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (16731%num) _ N16731 Logic.eq_refl.
have M16729 : List.In lo_module_0_stmt_49724 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 11! right. left. reflexivity. }
have N16729 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (16729%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M16729).
have [_ V16729] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (16729%num) _ N16729 Logic.eq_refl.
change (Store.acc (16735%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 64) (ones 64)) in V16735.
rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_ones 64)) in V16735.
change (Store.acc (16733%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 64) (ones 64)) in V16733.
rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_ones 64)) in V16733.
cbn [LoFirrtl.type_of_fexpr] in V16734. rewrite T16735 in V16734.
change (Store.acc (16734%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 64) (invB (Store.acc (16735%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in V16734.
rewrite V16735 invB_ones (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 64)) in V16734.
cbn [LoFirrtl.type_of_fexpr] in V16732. rewrite T14660 T16734 in V16732.
rewrite (NutProof.MscratchMaskedData.MscratchMaskedData.and_value _ _ _ _ T14660 T16734) V16734 in V16732.
have OldZero := andB0 (Store.acc (14660%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite W14660 in OldZero.
rewrite OldZero (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 64)) in V16732.
cbn [LoFirrtl.type_of_fexpr] in V16731. rewrite T16439 T16733 in V16731.
rewrite (NutProof.MscratchMaskedData.MscratchMaskedData.and_value _ _ _ _ T16439 T16733) V16733 in V16731.
have DataMask := andB1 (Store.acc (16439%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite W16439 in DataMask.
rewrite DataMask (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ W16439) in V16731.
cbn [LoFirrtl.type_of_fexpr] in V16729. rewrite T16732 T16731 in V16729.
rewrite (NutProof.MscratchMaskedData.MscratchMaskedData.or_value _ _ _ _ T16732 T16731) V16732 V16731 in V16729.
have ZeroData := or0B (Store.acc (16439%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite W16439 in ZeroData.
rewrite ZeroData (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ W16439) in V16729. exact V16729.
Qed.
Print Assumptions csrrsi_full_mask.
End ReferenceMscratchCSRRSIValue.
