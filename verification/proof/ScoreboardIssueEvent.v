From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 ScoreboardIssueEventBindings DUTIssueCaptureProgress ScoreboardAdmission
 RFWriteCone LoExpressionFacts.
Module ScoreboardIssueEvent.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply NutProof.ScoreboardIssueEventBindings.ScoreboardIssueEventBindings.control_equation_pending;
 cbn [NutProof.ScoreboardIssueEventBindings.ScoreboardIssueEventBindings.control_equation_statements List.In]; tauto.
Lemma event_bits {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 exists valid ready,
 Store.acc (8379%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::valid] /\
 Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::valid && ready] /\
 Store.acc (46039%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::ready && valid].
Proof.
 have TValid : TE.vtyp (8379%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
 { apply (ICP.wire_type choices phase previous inputs states view).
   cbn [ICP.wires List.In]; tauto. }
 have TReady : TE.vtyp (8030%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
 { apply (ICP.wire_type choices phase previous inputs states view).
   cbn [ICP.wires List.In]; tauto. }
 have TAlias := NutProof.ScoreboardIssueEventBindings.ScoreboardIssueEventBindings.ready_alias_type view.
 have [valid Valid] : exists bit, Store.acc (8379%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::bit].
 { apply (ICP.connection_bit choices phase previous inputs states view
     (8379%num) (@Eref VarOrder.T (46008%num)));
   [cbn [ICP.wires List.In]; tauto | cbn [ICP.statements List.In]; tauto]. }
 have [ready Ready] : exists bit, Store.acc (8030%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::bit].
 { apply (ICP.connection_bit choices phase previous inputs states view
     (8030%num) (@Eref VarOrder.T (41703%num)));
   [cbn [ICP.wires List.In]; tauto | cbn [ICP.statements List.In]; tauto]. }
 have Alias := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8031%num) (8030%num) 1 ltac:(member) TAlias.
 have AliasBit : Store.acc (8031%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::ready].
 { rewrite Alias Ready. by destruct ready. }
 have CaptureEquation := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8324%num)
   (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (8379%num)) (@Eref VarOrder.T (8030%num))) ltac:(member).
 have [_ Capture] := NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ CaptureEquation Logic.eq_refl.
 rewrite value_binary in Capture. cbn [LoFirrtl.type_of_fexpr] in Capture.
 rewrite TValid TReady !NutProof.RFWriteCone.RFWriteCone.value_ref Valid Ready in Capture.
 have FireEquation := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46039%num)
   (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (8031%num)) (@Eref VarOrder.T (8379%num))) ltac:(member).
 have [_ Fire] := NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ FireEquation Logic.eq_refl.
 rewrite value_binary in Fire. cbn [LoFirrtl.type_of_fexpr] in Fire.
 rewrite TAlias TValid !NutProof.RFWriteCone.RFWriteCone.value_ref AliasBit Valid in Fire.
 exists valid,ready. split; first exact Valid.
 rewrite Capture Fire. by destruct valid; destruct ready.
Qed.
Theorem issue_fire_equals_capture {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (46039%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
 Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have [valid [ready [_ [Capture Fire]]]] := event_bits view.
 rewrite Fire Capture. by destruct valid; destruct ready.
Qed.
Theorem capture_implies_valid {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = false ->
 Store.acc (8379%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true].
Proof.
 have [valid [ready [Valid [Capture _]]]] := event_bits view.
 rewrite Capture Valid. by destruct valid; destruct ready.
Qed.
Theorem capture_src1_admission {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = false ->
 Store.acc (46007%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] ->
 Store.acc (46181%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] ->
 Store.acc (46197%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false].
Proof.
 move=> Capture NoEX NoWB.
 exact (ScoreboardAdmission.ScoreboardAdmission.src1_admission view
   (capture_implies_valid view Capture) NoEX NoWB).
Qed.
Theorem capture_src2_admission {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = false ->
 Store.acc (46006%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] ->
 Store.acc (46130%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] ->
 Store.acc (46193%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false].
Proof.
 move=> Capture NoEX NoWB.
 exact (ScoreboardAdmission.ScoreboardAdmission.src2_admission view
   (capture_implies_valid view Capture) NoEX NoWB).
Qed.
Print Assumptions issue_fire_equals_capture.
Print Assumptions capture_implies_valid.
Print Assumptions capture_src1_admission.
Print Assumptions capture_src2_admission.
End ScoreboardIssueEvent.
