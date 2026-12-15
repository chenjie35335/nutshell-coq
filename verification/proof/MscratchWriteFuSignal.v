From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView MscratchWriteOwnerSignal MscratchWriteOwnerBindings MscratchWriteFuCode DUTIssueControlContract DUTIssueControlTypes ParameterizedRFTransitionCone LoExpressionFacts.
Module MscratchWriteFuSignal.


Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.pending;
 cbn [MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.statements List.In]; tauto.
Theorem write_has_csr_fu {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (43834%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 Store.acc (7967%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 3.
Proof.
 move=> Active.
 have L43804:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (43834%num) (43804%num) (43839%num) ltac:(member)) Active.
 have L43314:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (43804%num) (43314%num) (44026%num) ltac:(member)) L43804.
 have L44040:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (43314%num) (44040%num) (44039%num) ltac:(member)) L43314.
 have L44042:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (44040%num) (44042%num) (44041%num) ltac:(member)) L44040.
 have L41543:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (44042%num) (41543%num) (44045%num) ltac:(member)) L44042.
 have L41542:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view (41543%num) (41542%num) ltac:(member)) L41543.
 have L41788:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_ref_zero view (41542%num) (41788%num) ltac:(member)) L41542.
 have L41813:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (41788%num) (41813%num) (41812%num) ltac:(member)) L41788.
 have L41814:=MscratchWriteFuCode.MscratchWriteFuCode.nonzero_transfer _ _
 (MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (41813%num) (41814%num) (8009%num) ltac:(member)) L41813.
 have Width:size (Store.acc (7967%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=3.
 { by rewrite DUTIssueControlContract.DUTIssueControlContract.observed_fu ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 have Typ:=DUTIssueControlContract.DUTIssueControlContract.issue_type view (7967%num) 3
 ltac:(cbn [DUTIssueControlTypes.dut_issue_control_type_frontier List.In]; tauto).
 have [_ Saved] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (41814%num) _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41814%num)
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7967%num)) (@Econst VarOrder.T (Fuint 2) [::true;true])) ltac:(member)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Saved.
 cbn [LoFirrtl.type_of_fexpr] in Saved. rewrite Typ in Saved.
 change (Store.acc (41814%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1)
 (LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 3) (Fuint 2)
 (Store.acc (7967%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) [::true;true])) in Saved.
 rewrite Saved in L41814.
 exact (MscratchWriteFuCode.MscratchWriteFuCode.code3_from_active_comparison _ Width L41814).
Qed.
Print Assumptions write_has_csr_fu.
End MscratchWriteFuSignal.
