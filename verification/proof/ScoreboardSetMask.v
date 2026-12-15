From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 ScoreboardMaskBindings ScoreboardSetMaskArithmetic ScoreboardIssueEvent
 DUTQueueIssueWire DUTQueueIssueTypes RFWriteCone LoExpressionFacts
 ParameterizedRFTransitionCone.
Module ScoreboardSetMask.







Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply NutProof.ScoreboardMaskBindings.ScoreboardMaskBindings.control_equation_pending;
 cbn [NutProof.ScoreboardMaskBindings.ScoreboardMaskBindings.control_equation_statements List.In]; tauto.
Ltac rd_type := apply QueueIssueWire.issue_wire_type;
 cbn [queue_issue_type_frontier List.In]; tauto.
Lemma issue_rd_views {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 size (Store.acc (8096%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5 /\
 Store.acc (8332%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (8096%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have T0 : TE.vtyp (8096%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5 by rd_type.
 have T1 : TE.vtyp (8332%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5 by rd_type.
 have Source := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8096%num) (1202%num) 5 ltac:(member) T0.
 have Dest := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8332%num) (8096%num) 5 ltac:(member) T1.
 have Width : size (Store.acc (8096%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
 { by rewrite Source NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 split; first exact Width.
 rewrite Dest. exact (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width).
Qed.
(* The actual shifted constant is 63 bits because a dynamic 5-bit shift can
   add up to 31 bits. The subsequent extract reduces it to the 32-bit mask. *)
Lemma extracted_rd_mask {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (46038%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32 /\
 Store.acc (46038%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = NutProof.ScoreboardSetMaskArithmetic.ScoreboardSetMaskArithmetic.onehot (Store.acc (8096%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have TRD : TE.vtyp (8096%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5 by rd_type.
 have ShiftEquation := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46040%num)
   (@Eprim_binop VarOrder.T Bdshl (@Econst VarOrder.T (Fuint 32) (from_nat 32 1))
     (@Eref VarOrder.T (8096%num))) ltac:(member).
 have [TShift Shift] := NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ ShiftEquation Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Shift.
 rewrite value_binary in Shift. cbn [LoFirrtl.type_of_fexpr] in Shift.
 rewrite TRD !NutProof.RFWriteCone.RFWriteCone.value_ref in Shift.
 change (Store.acc (46040%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
   NutProof.ScoreboardSetMaskArithmetic.ScoreboardSetMaskArithmetic.shifted (Store.acc (8096%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) in Shift.
 have ExtractEquation := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46038%num)
   (@Eprim_unop VarOrder.T (Uextr 31 0) (@Eref VarOrder.T (46040%num))) ltac:(member).
 have [TExtract Extract] := NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ ExtractEquation Logic.eq_refl.
 change (TE.vtyp (46038%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32) in TExtract.
 change (Store.acc (46038%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
   firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (46040%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in Extract.
 split; first exact TExtract.
 rewrite Extract Shift.
 apply NutProof.ScoreboardSetMaskArithmetic.ScoreboardSetMaskArithmetic.extracted_onehot. exact (proj1 (issue_rd_views view)).
Qed.
Theorem set_mask_in_view {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (46029%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
 if is_zero (Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
 then nseq 32 false else NutProof.ScoreboardSetMaskArithmetic.ScoreboardSetMaskArithmetic.onehot (Store.acc (8332%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have [TExtract Extract] := extracted_rd_mask view.
 have SetEquation := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46029%num)
   (@Emux VarOrder.T (@Eref VarOrder.T (46039%num)) (@Eref VarOrder.T (46038%num))
     (@Econst VarOrder.T (Fuint 1) [::false])) ltac:(member).
 have [_ SetValue] := NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ SetEquation Logic.eq_refl.
 rewrite NutProof.RFWriteCone.RFWriteCone.value_mux in SetValue. cbn [LoFirrtl.type_of_fexpr] in SetValue.
 rewrite TExtract !NutProof.RFWriteCone.RFWriteCone.value_ref in SetValue.
 have Fire := ScoreboardIssueEvent.ScoreboardIssueEvent.issue_fire_equals_capture view.
 have [_ RD] := issue_rd_views view.
 rewrite SetValue Fire Extract RD.
 rewrite !zext0.
 case: (is_zero (Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - reflexivity.
 - change (firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (NutProof.ScoreboardSetMaskArithmetic.ScoreboardSetMaskArithmetic.onehot (Store.acc (8096%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) =
     NutProof.ScoreboardSetMaskArithmetic.ScoreboardSetMaskArithmetic.onehot (Store.acc (8096%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
   exact (NutProof.ScoreboardSetMaskArithmetic.ScoreboardSetMaskArithmetic.fit_onehot _).
Qed.
Theorem capture_sets_issue_destination {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = false ->
 Store.acc (46029%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = NutProof.ScoreboardSetMaskArithmetic.ScoreboardSetMaskArithmetic.onehot (Store.acc (8332%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=> Capture. by rewrite (set_mask_in_view view) Capture. Qed.
Theorem no_capture_set_zero {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = true ->
 Store.acc (46029%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 32 false.
Proof. move=> NoCapture. by rewrite (set_mask_in_view view) NoCapture. Qed.
Print Assumptions issue_rd_views.
Print Assumptions set_mask_in_view.
Print Assumptions capture_sets_issue_destination.
Print Assumptions no_capture_set_zero.
End ScoreboardSetMask.
