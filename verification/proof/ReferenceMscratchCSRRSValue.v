From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMscratchCertificates ReferenceMscratchTypes ReferenceMscratchBranches MscratchMaskedData ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module ReferenceMscratchCSRRSValue.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma csrrs_full_mask {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (19514%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (19224%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
have T19520 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (19520%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 24! right; left; reflexivity).
have T19519 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (19519%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 25! right; left; reflexivity).
have T19517 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (19517%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 26! right; left; reflexivity).
have T19518 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (19518%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 27! right; left; reflexivity).
have T19516 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (19516%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 28! right; left; reflexivity).
have T19514 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (19514%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 29! right; left; reflexivity).
have T14660 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (14660%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 67! right; left; reflexivity).
have T19224 := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (19224%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 72! right; left; reflexivity).
have W14660 := NutProof.ReferenceMscratchBranches.ReferenceMscratchBranches.selected_width view (14660%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 67! right; left; reflexivity).
have W19224 := NutProof.ReferenceMscratchBranches.ReferenceMscratchBranches.selected_width view (19224%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 72! right; left; reflexivity).
have M19520 : List.In lo_module_0_stmt_46954 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 24! right. left. reflexivity. }
have N19520 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (19520%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M19520).
have [_ V19520] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (19520%num) _ N19520 Logic.eq_refl.
have M19519 : List.In lo_module_0_stmt_46955 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 25! right. left. reflexivity. }
have N19519 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (19519%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M19519).
have [_ V19519] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (19519%num) _ N19519 Logic.eq_refl.
have M19517 : List.In lo_module_0_stmt_46956 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 26! right. left. reflexivity. }
have N19517 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (19517%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M19517).
have [_ V19517] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (19517%num) _ N19517 Logic.eq_refl.
have M19518 : List.In lo_module_0_stmt_46957 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 27! right. left. reflexivity. }
have N19518 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (19518%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M19518).
have [_ V19518] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (19518%num) _ N19518 Logic.eq_refl.
have M19516 : List.In lo_module_0_stmt_46958 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 28! right. left. reflexivity. }
have N19516 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (19516%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M19516).
have [_ V19516] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (19516%num) _ N19516 Logic.eq_refl.
have M19514 : List.In lo_module_0_stmt_46959 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 29! right. left. reflexivity. }
have N19514 := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (19514%num) _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ M19514).
have [_ V19514] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (19514%num) _ N19514 Logic.eq_refl.
change (Store.acc (19520%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 64) (ones 64)) in V19520.
rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_ones 64)) in V19520.
change (Store.acc (19518%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 64) (ones 64)) in V19518.
rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_ones 64)) in V19518.
cbn [LoFirrtl.type_of_fexpr] in V19519. rewrite T19520 in V19519.
change (Store.acc (19519%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 64) (invB (Store.acc (19520%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in V19519.
rewrite V19520 invB_ones (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 64)) in V19519.
cbn [LoFirrtl.type_of_fexpr] in V19517. rewrite T14660 T19519 in V19517.
rewrite (NutProof.MscratchMaskedData.MscratchMaskedData.and_value _ _ _ _ T14660 T19519) V19519 in V19517.
have OldZero := andB0 (Store.acc (14660%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite W14660 in OldZero.
rewrite OldZero (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 64)) in V19517.
cbn [LoFirrtl.type_of_fexpr] in V19516. rewrite T19224 T19518 in V19516.
rewrite (NutProof.MscratchMaskedData.MscratchMaskedData.and_value _ _ _ _ T19224 T19518) V19518 in V19516.
have DataMask := andB1 (Store.acc (19224%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite W19224 in DataMask.
rewrite DataMask (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ W19224) in V19516.
cbn [LoFirrtl.type_of_fexpr] in V19514. rewrite T19517 T19516 in V19514.
rewrite (NutProof.MscratchMaskedData.MscratchMaskedData.or_value _ _ _ _ T19517 T19516) V19517 V19516 in V19514.
have ZeroData := or0B (Store.acc (19224%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite W19224 in ZeroData.
rewrite ZeroData (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ W19224) in V19514. exact V19514.
Qed.
Print Assumptions csrrs_full_mask.
End ReferenceMscratchCSRRSValue.
