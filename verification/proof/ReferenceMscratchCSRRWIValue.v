From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMscratchCertificates ReferenceMscratchTypes ReferenceMscratchBranches MscratchMaskedData ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module ReferenceMscratchCSRRWIValue.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma csrrwi_full_mask {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (17629%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (17339%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
have T17635 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (17635%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 12! right; left; reflexivity).
have T17634 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (17634%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 13! right; left; reflexivity).
have T17632 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (17632%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 14! right; left; reflexivity).
have T17633 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (17633%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 15! right; left; reflexivity).
have T17631 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (17631%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 16! right; left; reflexivity).
have T17629 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (17629%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 17! right; left; reflexivity).
have T14660 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (14660%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 67! right; left; reflexivity).
have T17339 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (17339%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 70! right; left; reflexivity).
have W14660 := NutProof.ReferenceMscratchBranches.ReferenceMscratchBranches.selected_width view (14660%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 67! right; left; reflexivity).
have W17339 := NutProof.ReferenceMscratchBranches.ReferenceMscratchBranches.selected_width view (17339%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 70! right; left; reflexivity).
have M17635 : List.In lo_module_0_stmt_48825 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 12! right. left. reflexivity. }
have N17635 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (17635%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M17635).
have [_ V17635] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (17635%num) _ N17635 Logic.eq_refl.
have M17634 : List.In lo_module_0_stmt_48826 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 13! right. left. reflexivity. }
have N17634 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (17634%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M17634).
have [_ V17634] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (17634%num) _ N17634 Logic.eq_refl.
have M17632 : List.In lo_module_0_stmt_48827 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 14! right. left. reflexivity. }
have N17632 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (17632%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M17632).
have [_ V17632] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (17632%num) _ N17632 Logic.eq_refl.
have M17633 : List.In lo_module_0_stmt_48828 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 15! right. left. reflexivity. }
have N17633 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (17633%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M17633).
have [_ V17633] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (17633%num) _ N17633 Logic.eq_refl.
have M17631 : List.In lo_module_0_stmt_48829 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 16! right. left. reflexivity. }
have N17631 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (17631%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M17631).
have [_ V17631] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (17631%num) _ N17631 Logic.eq_refl.
have M17629 : List.In lo_module_0_stmt_48830 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 17! right. left. reflexivity. }
have N17629 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (17629%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M17629).
have [_ V17629] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (17629%num) _ N17629 Logic.eq_refl.
change (Store.acc (17635%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 64) (ones 64)) in V17635.
rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_ones 64)) in V17635.
change (Store.acc (17633%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 64) (ones 64)) in V17633.
rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_ones 64)) in V17633.
cbn [LoFirrtl.type_of_fexpr] in V17634. rewrite T17635 in V17634.
change (Store.acc (17634%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 64) (invB (Store.acc (17635%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in V17634.
rewrite V17635 invB_ones (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 64)) in V17634.
cbn [LoFirrtl.type_of_fexpr] in V17632. rewrite T14660 T17634 in V17632.
rewrite (NutProof.MscratchMaskedData.MscratchMaskedData.and_value _ _ _ _ T14660 T17634) V17634 in V17632.
have OldZero := andB0 (Store.acc (14660%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite W14660 in OldZero.
rewrite OldZero (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 64)) in V17632.
cbn [LoFirrtl.type_of_fexpr] in V17631. rewrite T17339 T17633 in V17631.
rewrite (NutProof.MscratchMaskedData.MscratchMaskedData.and_value _ _ _ _ T17339 T17633) V17633 in V17631.
have DataMask := andB1 (Store.acc (17339%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite W17339 in DataMask.
rewrite DataMask (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ W17339) in V17631.
cbn [LoFirrtl.type_of_fexpr] in V17629. rewrite T17632 T17631 in V17629.
rewrite (NutProof.MscratchMaskedData.MscratchMaskedData.or_value _ _ _ _ T17632 T17631) V17632 V17631 in V17629.
have ZeroData := or0B (Store.acc (17339%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite W17339 in ZeroData.
rewrite ZeroData (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ W17339) in V17629. exact V17629.
Qed.
Print Assumptions csrrwi_full_mask.
End ReferenceMscratchCSRRWIValue.
