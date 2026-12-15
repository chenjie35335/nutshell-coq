From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 ScoreboardCoverageBase ScoreboardWBWriterOriginBindings DUTIssueCaptureProgress
 WBUValidTransition WBUControlFields WBUControlBindings EXValidFields EXValidBindings
 DUTIssueControlContract EffectiveWriteIntent EffectiveWriteIntentBindings
 ParameterizedRFTransitionCone.
Module ScoreboardWBWriterOrigin.




Import ScoreboardWBWriterOriginBindings.ScoreboardWBWriterOriginBindings.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply control_equation_pending; cbn [control_equation_statements List.In]; tauto.
Ltac imember := apply DUTIssueCaptureProgress.ICP.member_pending;
 cbn [DUTIssueCaptureProgress.ICP.statements List.In]; tauto.
Ltac itype := apply DUTIssueCaptureProgress.ICP.wire_type;
 cbn [DUTIssueCaptureProgress.ICP.wires List.In]; tauto.

(* 7952 is the always-ready WB input, not EX output valid. The latter is
   8318, connected to 41702 = EX input valid AND completion-ready. *)
Theorem wb_capture_implies_ex_valid {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (8256%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = false ->
 is_zero (Store.acc (8009%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = false.
Proof.
 have [MDU LSU] := completion_wire_type view.
 have [T51 _] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41751%num)
   (@Emux VarOrder.T (@Eref VarOrder.T (41753%num))
     (@Eref VarOrder.T (41741%num)) (@Econst VarOrder.T (Fuint 1) [::true])) ltac:(member).
 cbn [LoFirrtl.type_of_fexpr] in T51. rewrite LSU in T51.
 change (TE.vtyp (41751%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1) in T51.
 have [T50 _] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41750%num)
   (@Emux VarOrder.T (@Eref VarOrder.T (41752%num))
     (@Eref VarOrder.T (41740%num)) (@Eref VarOrder.T (41751%num))) ltac:(member).
 cbn [LoFirrtl.type_of_fexpr] in T50. rewrite MDU T51 in T50.
 change (TE.vtyp (41750%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1) in T50.
 have [completion Completion] := EffectiveWriteIntent.EffectiveWriteIntent.node_bit view (41750%num)
   (@Emux VarOrder.T (@Eref VarOrder.T (41752%num))
     (@Eref VarOrder.T (41740%num)) (@Eref VarOrder.T (41751%num))) ltac:(member) T50.
 have EXType : TE.vtyp (8009%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 by itype.
 have OutputType : TE.vtyp (8318%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 by itype.
 have ReadyType : TE.vtyp (7952%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 by itype.
 have [live Live] := EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view
   (8009%num) (7680%num) ltac:(imember) EXType.
 have [ready Ready] := DUTIssueCaptureProgress.ICP.connection_bit choices phase previous inputs states
   view (7952%num) (@Econst VarOrder.T (Fuint 1) [::true])
   ltac:(cbn [DUTIssueCaptureProgress.ICP.wires List.In]; tauto)
   ltac:(cbn [DUTIssueCaptureProgress.ICP.statements List.In]; tauto).
 have ValidNode := EffectiveWriteIntent.EffectiveWriteIntent.band_value view
   (41702%num) (8009%num) (41750%num) live completion ltac:(member) EXType T50 Live Completion.
 have Output := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8318%num) (41702%num) 1 ltac:(imember) OutputType.
 rewrite ValidNode in Output.
 have OutputBit : Store.acc (8318%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [:: live && completion].
 { rewrite Output. by destruct live,completion. }
 have Capture := EffectiveWriteIntent.EffectiveWriteIntent.band_value view
   (8256%num) (8318%num) (7952%num) (live && completion) ready
   ltac:(imember) OutputType ReadyType OutputBit Ready.
 move=> Nonzero. rewrite Capture in Nonzero. rewrite Live.
 destruct live,completion,ready; cbn in Nonzero |- *; try discriminate; reflexivity.
Qed.

Theorem next_wb_writer_origin choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) index :
 ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer
   (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1) (7568%num) (7476%num) (7474%num) index ->
 is_zero (Store.acc (8256%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) = false /\
 ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer
   (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) (7680%num) (7588%num) (7586%num) index.
Proof.
 move=> [Live [Wen Dest]].
 have WBObserved : Store.acc (7921%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1) = firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (7568%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)).
 { apply WBUControlFields.WBUControlFields.control_reference;
   [cbn [WBUControlBindings.WBUControlBindings.control_equation_statements List.In]; tauto |
    cbn [WBUControlBindings.WBUControlBindings.control_frontier List.In]; tauto]. }
 have Transfer := WBUValidTransition.WBUValidTransition.valid_transition_two_views
   choices p0 p1 older i0 s0 i1 s1 v0 v1.
 have Capture : is_zero (Store.acc (8256%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) = false.
 { rewrite -WBObserved Transfer in Live.
   destruct (is_zero (Store.acc (1297%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)));
   destruct (is_zero (Store.acc (8320%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)));
   destruct (is_zero (Store.acc (8256%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)));
   cbn in Live |- *; try discriminate; reflexivity. }
 have EXLive := wb_capture_implies_ex_valid v0 Capture.
 have EXObserved : Store.acc (8009%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) = firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (7680%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)).
 { apply EXValidFields.EXValidFields.control_reference;
   [cbn [EXValidBindings.EXValidBindings.control_equation_statements List.In]; tauto |
    cbn [EXValidBindings.EXValidBindings.control_frontier List.In]; tauto]. }
 have [_ [DestField WenField]] := WBUControlFields.WBUControlFields.control_fields_two_views
   choices p0 p1 older i0 s0 i1 s1 v0 v1 Capture.
 rewrite -(WBUControlFields.WBUControlFields.observed_wen_payload v1) WenField in Wen.
 rewrite -(WBUControlFields.WBUControlFields.observed_dest v1) DestField
   (DUTIssueControlContract.DUTIssueControlContract.observed_dest v0) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Dest.
 have EffectiveType : TE.vtyp (41698%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types v0) = Fuint 1.
 {apply EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.target_type.
  cbn [EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.targets List.In]; tauto. }
 have [effective Effective] := EffectiveWriteIntent.EffectiveWriteIntent.node_bit v0 (41698%num)
   (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41785%num)) (@Eref VarOrder.T (41784%num)))
   ltac:(apply EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_pending;
    cbn [EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_statements List.In]; tauto) EffectiveType.
 have EffectiveTrue : Store.acc (41698%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) = [::true].
 { rewrite Effective in Wen. destruct effective; [exact Effective | discriminate Wen]. }
 have Raw := EffectiveWriteIntent.EffectiveWriteIntent.ex_effective_implies_raw v0 EffectiveTrue.
 rewrite (DUTIssueControlContract.DUTIssueControlContract.observed_wen v0) in Raw.
 split; first exact Capture.
 split; first by rewrite -EXObserved.
 split; [by rewrite Raw | exact Dest].
Qed.
Print Assumptions wb_capture_implies_ex_valid.
Print Assumptions next_wb_writer_origin.
End ScoreboardWBWriterOrigin.
