From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMscratchCertificates ReferenceMscratchTypes ReferenceMscratchBranches MscratchMaskedData ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module ReferenceMscratchCSRRWValue.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma csrrw_full_mask {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (20416%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (20421%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
have T20423 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (20423%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 30! right; left; reflexivity).
have T20422 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (20422%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 31! right; left; reflexivity).
have T20419 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (20419%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 32! right; left; reflexivity).
have T20420 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (20420%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 34! right; left; reflexivity).
have T20418 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (20418%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 35! right; left; reflexivity).
have T20416 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (20416%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 36! right; left; reflexivity).
have T14660 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (14660%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 67! right; left; reflexivity).
have T20421 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (20421%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 33! right; left; reflexivity).
have W14660 := NutProof.ReferenceMscratchBranches.ReferenceMscratchBranches.selected_width view (14660%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 67! right; left; reflexivity).
have W20421 := NutProof.ReferenceMscratchBranches.ReferenceMscratchBranches.selected_width view (20421%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 33! right; left; reflexivity).
have M20423 : List.In lo_module_0_stmt_46034 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 30! right. left. reflexivity. }
have N20423 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (20423%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M20423).
have [_ V20423] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (20423%num) _ N20423 Logic.eq_refl.
have M20422 : List.In lo_module_0_stmt_46035 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 31! right. left. reflexivity. }
have N20422 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (20422%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M20422).
have [_ V20422] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (20422%num) _ N20422 Logic.eq_refl.
have M20419 : List.In lo_module_0_stmt_46036 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 32! right. left. reflexivity. }
have N20419 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (20419%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M20419).
have [_ V20419] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (20419%num) _ N20419 Logic.eq_refl.
have M20420 : List.In lo_module_0_stmt_46037 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 34! right. left. reflexivity. }
have N20420 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (20420%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M20420).
have [_ V20420] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (20420%num) _ N20420 Logic.eq_refl.
have M20418 : List.In lo_module_0_stmt_46039 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 35! right. left. reflexivity. }
have N20418 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (20418%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M20418).
have [_ V20418] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (20418%num) _ N20418 Logic.eq_refl.
have M20416 : List.In lo_module_0_stmt_46040 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 36! right. left. reflexivity. }
have N20416 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (20416%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M20416).
have [_ V20416] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (20416%num) _ N20416 Logic.eq_refl.
change (Store.acc (20423%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 64) (ones 64)) in V20423.
rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_ones 64)) in V20423.
change (Store.acc (20420%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 64) (ones 64)) in V20420.
rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_ones 64)) in V20420.
cbn [LoFirrtl.type_of_fexpr] in V20422. rewrite T20423 in V20422.
change (Store.acc (20422%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 64) (invB (Store.acc (20423%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in V20422.
rewrite V20423 invB_ones (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 64)) in V20422.
cbn [LoFirrtl.type_of_fexpr] in V20419. rewrite T14660 T20422 in V20419.
rewrite (NutProof.MscratchMaskedData.MscratchMaskedData.and_value _ _ _ _ T14660 T20422) V20422 in V20419.
have OldZero := andB0 (Store.acc (14660%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite W14660 in OldZero.
rewrite OldZero (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 64)) in V20419.
cbn [LoFirrtl.type_of_fexpr] in V20418. rewrite T20421 T20420 in V20418.
rewrite (NutProof.MscratchMaskedData.MscratchMaskedData.and_value _ _ _ _ T20421 T20420) V20420 in V20418.
have DataMask := andB1 (Store.acc (20421%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite W20421 in DataMask.
rewrite DataMask (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ W20421) in V20418.
cbn [LoFirrtl.type_of_fexpr] in V20416. rewrite T20419 T20418 in V20416.
rewrite (NutProof.MscratchMaskedData.MscratchMaskedData.or_value _ _ _ _ T20419 T20418) V20419 V20418 in V20416.
have ZeroData := or0B (Store.acc (20421%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite W20421 in ZeroData.
rewrite ZeroData (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ W20421) in V20416. exact V20416.
Qed.
Print Assumptions csrrw_full_mask.
End ReferenceMscratchCSRRWValue.
