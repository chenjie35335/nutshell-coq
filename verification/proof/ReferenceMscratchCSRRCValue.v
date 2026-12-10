From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMscratchCertificates ReferenceMscratchTypes ReferenceMscratchBranches MscratchMaskedData ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module ReferenceMscratchCSRRCValue.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma csrrc_full_mask {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (18588%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (18298%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
have T18594 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (18594%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 18! right; left; reflexivity).
have T18593 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (18593%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 19! right; left; reflexivity).
have T18591 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (18591%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 20! right; left; reflexivity).
have T18592 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (18592%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 21! right; left; reflexivity).
have T18590 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (18590%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 22! right; left; reflexivity).
have T18588 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (18588%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 23! right; left; reflexivity).
have T14660 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (14660%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 67! right; left; reflexivity).
have T18298 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (18298%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 71! right; left; reflexivity).
have W14660 := NutProof.ReferenceMscratchBranches.ReferenceMscratchBranches.selected_width view (14660%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 67! right; left; reflexivity).
have W18298 := NutProof.ReferenceMscratchBranches.ReferenceMscratchBranches.selected_width view (18298%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 71! right; left; reflexivity).
have M18594 : List.In lo_module_0_stmt_47873 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 18! right. left. reflexivity. }
have N18594 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (18594%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M18594).
have [_ V18594] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (18594%num) _ N18594 Logic.eq_refl.
have M18593 : List.In lo_module_0_stmt_47874 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 19! right. left. reflexivity. }
have N18593 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (18593%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M18593).
have [_ V18593] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (18593%num) _ N18593 Logic.eq_refl.
have M18591 : List.In lo_module_0_stmt_47875 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 20! right. left. reflexivity. }
have N18591 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (18591%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M18591).
have [_ V18591] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (18591%num) _ N18591 Logic.eq_refl.
have M18592 : List.In lo_module_0_stmt_47876 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 21! right. left. reflexivity. }
have N18592 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (18592%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M18592).
have [_ V18592] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (18592%num) _ N18592 Logic.eq_refl.
have M18590 : List.In lo_module_0_stmt_47877 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 22! right. left. reflexivity. }
have N18590 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (18590%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M18590).
have [_ V18590] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (18590%num) _ N18590 Logic.eq_refl.
have M18588 : List.In lo_module_0_stmt_47878 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 23! right. left. reflexivity. }
have N18588 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (18588%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M18588).
have [_ V18588] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (18588%num) _ N18588 Logic.eq_refl.
change (Store.acc (18594%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 64) (ones 64)) in V18594.
rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_ones 64)) in V18594.
change (Store.acc (18592%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 64) (ones 64)) in V18592.
rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_ones 64)) in V18592.
cbn [LoFirrtl.type_of_fexpr] in V18593. rewrite T18594 in V18593.
change (Store.acc (18593%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 64) (invB (Store.acc (18594%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in V18593.
rewrite V18594 invB_ones (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 64)) in V18593.
cbn [LoFirrtl.type_of_fexpr] in V18591. rewrite T14660 T18593 in V18591.
rewrite (NutProof.MscratchMaskedData.MscratchMaskedData.and_value _ _ _ _ T14660 T18593) V18593 in V18591.
have OldZero := andB0 (Store.acc (14660%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite W14660 in OldZero.
rewrite OldZero (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 64)) in V18591.
cbn [LoFirrtl.type_of_fexpr] in V18590. rewrite T18298 T18592 in V18590.
rewrite (NutProof.MscratchMaskedData.MscratchMaskedData.and_value _ _ _ _ T18298 T18592) V18592 in V18590.
have DataMask := andB1 (Store.acc (18298%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite W18298 in DataMask.
rewrite DataMask (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ W18298) in V18590.
cbn [LoFirrtl.type_of_fexpr] in V18588. rewrite T18591 T18590 in V18588.
rewrite (NutProof.MscratchMaskedData.MscratchMaskedData.or_value _ _ _ _ T18591 T18590) V18591 V18590 in V18588.
have ZeroData := or0B (Store.acc (18298%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite W18298 in ZeroData.
rewrite ZeroData (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ W18298) in V18588. exact V18588.
Qed.
Print Assumptions csrrc_full_mask.
End ReferenceMscratchCSRRCValue.
