From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 ScoreboardMaskBindings ScoreboardProducerBindings ScoreboardProducerView
 ScoreboardClearMaskCone ScoreboardSetMaskArithmetic EffectiveWriteIntent
 WBUControlFields WBUControlBindings RFWriteCone LoExpressionFacts
 ParameterizedRFTransitionCone ValueFlowCertificates FastLoSegments NutCoreSegmentCertificates.
Module ScoreboardClearMask.







Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply ScoreboardMaskBindings.ScoreboardMaskBindings.control_equation_pending;
 cbn [ScoreboardMaskBindings.ScoreboardMaskBindings.control_equation_statements List.In]; tauto.
Ltac wb_type := apply WBUControlFields.WBUControlFields.control_type;
 cbn [WBUControlBindings.WBUControlBindings.control_frontier List.In]; tauto.
Lemma wb_rd_width {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 size (Store.acc (8027%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
Proof.
 rewrite (WBUControlFields.WBUControlFields.observed_dest view).
 by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Lemma producer_types {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (8023%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 TE.vtyp (8021%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 TE.vtyp (8019%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5.
Proof.
 repeat split; apply (NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact ScoreboardProducerView.ScoreboardProducerView.initial_8023.
 - exact ScoreboardProducerView.ScoreboardProducerView.frame_8023.
 - rewrite type_env_filter nut_segment_declarations_correct. exact ScoreboardProducerView.ScoreboardProducerView.initial_8021.
 - exact ScoreboardProducerView.ScoreboardProducerView.frame_8021.
 - rewrite type_env_filter nut_segment_declarations_correct. exact ScoreboardProducerView.ScoreboardProducerView.initial_8019.
 - exact ScoreboardProducerView.ScoreboardProducerView.frame_8019.
Qed.
Lemma cone_pending st : List.In st NutProof.ScoreboardClearMaskCone.ScoreboardClearMaskCone.cone -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 cbn [NutProof.ScoreboardClearMaskCone.ScoreboardClearMaskCone.cone List.In]. move=> Member.
 repeat destruct Member as [Equal|Member]; try contradiction; subst st;
 first [apply ScoreboardMaskBindings.ScoreboardMaskBindings.control_equation_pending; cbn [ScoreboardMaskBindings.ScoreboardMaskBindings.control_equation_statements List.In]; tauto |
        apply ScoreboardProducerBindings.ScoreboardProducerBindings.control_equation_pending; cbn [ScoreboardProducerBindings.ScoreboardProducerBindings.control_equation_statements List.In]; tauto].
Qed.
Lemma cone_equations {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) NutProof.ScoreboardClearMaskCone.ScoreboardClearMaskCone.cone.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Tags : all (fun st => match st with Snode _ _ => true | _ => false end) NutProof.ScoreboardClearMaskCone.ScoreboardClearMaskCone.cone = true by reflexivity.
 have Tag := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Tags Member.
 have Pending := cone_pending st Member.
 destruct st; try discriminate Tag. exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Lemma extracted_wb_mask {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (46041%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32 /\
 Store.acc (46041%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = NutProof.ScoreboardSetMaskArithmetic.ScoreboardSetMaskArithmetic.onehot (Store.acc (8027%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have TRD : TE.vtyp (8027%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 5 by wb_type.
 have ShiftEquation := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46043%num)
   (@Eprim_binop VarOrder.T Bdshl (@Econst VarOrder.T (Fuint 32) (from_nat 32 1))
     (@Eref VarOrder.T (8027%num))) ltac:(member).
 have [TShift Shift] := NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ ShiftEquation Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Shift.
 rewrite value_binary in Shift. cbn [LoFirrtl.type_of_fexpr] in Shift.
 rewrite TRD !NutProof.RFWriteCone.RFWriteCone.value_ref in Shift.
 change (Store.acc (46043%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
   NutProof.ScoreboardSetMaskArithmetic.ScoreboardSetMaskArithmetic.shifted (Store.acc (8027%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) in Shift.
 have ExtractEquation := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46041%num)
   (@Eprim_unop VarOrder.T (Uextr 31 0) (@Eref VarOrder.T (46043%num))) ltac:(member).
 have [TExtract Extract] := NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ ExtractEquation Logic.eq_refl.
 change (TE.vtyp (46041%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32) in TExtract.
 change (Store.acc (46041%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
   firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (46043%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) in Extract.
 split; first exact TExtract.
 rewrite Extract Shift.
 apply NutProof.ScoreboardSetMaskArithmetic.ScoreboardSetMaskArithmetic.extracted_onehot. exact (wb_rd_width view).
Qed.
Theorem clear_mask_in_view {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (46032%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
 if is_zero (Store.acc (46042%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
 then nseq 32 false else NutProof.ScoreboardSetMaskArithmetic.ScoreboardSetMaskArithmetic.onehot (Store.acc (8027%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have [TExtract Extract] := extracted_wb_mask view.
 have Equation := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46032%num)
   (@Emux VarOrder.T (@Eref VarOrder.T (46042%num)) (@Eref VarOrder.T (46041%num))
     (@Econst VarOrder.T (Fuint 32) (nseq 32 false))) ltac:(member).
 have [_ Clear] := NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ Equation Logic.eq_refl.
 rewrite NutProof.RFWriteCone.RFWriteCone.value_mux in Clear. cbn [LoFirrtl.type_of_fexpr] in Clear.
 rewrite TExtract !NutProof.RFWriteCone.RFWriteCone.value_ref in Clear.
 rewrite Clear Extract.
 case: (is_zero (Store.acc (46042%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - reflexivity.
 - change (firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (zext 0 (NutProof.ScoreboardSetMaskArithmetic.ScoreboardSetMaskArithmetic.onehot (Store.acc (8027%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))) =
     NutProof.ScoreboardSetMaskArithmetic.ScoreboardSetMaskArithmetic.onehot (Store.acc (8027%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
   rewrite zext0. exact (NutProof.ScoreboardSetMaskArithmetic.ScoreboardSetMaskArithmetic.fit_onehot _).
Qed.
(* The clear mask is either zero or the one-hot mask for the actual WB
   destination; this does not assert anything about the condition's truth. *)
Theorem clear_only_wb_destination {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (46032%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 32 false \/
 Store.acc (46032%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = NutProof.ScoreboardSetMaskArithmetic.ScoreboardSetMaskArithmetic.onehot (Store.acc (8027%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (clear_mask_in_view view).
 case: (is_zero (Store.acc (46042%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))); [by left | by right].
Qed.
Theorem live_ex_same_destination_protects_clear {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8009%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true] ->
 Store.acc (7963%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true] ->
 Store.acc (8027%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (7962%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc (8027%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) <> nseq 5 false ->
 Store.acc (46032%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 32 false.
Proof.
 move=> Live Raw Same Nonzero.
 have [EXValid [EXRaw EXRD]] := ScoreboardProducerView.ScoreboardProducerView.ex_producer_aliases choices phase previous inputs states view.
 rewrite Live in EXValid. rewrite Raw in EXRaw.
 change (Store.acc (8023%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true]) in EXValid.
 change (Store.acc (8021%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true]) in EXRaw.
 rewrite -Same (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ (wb_rd_width view)) in EXRD.
 have [TV [TW TD]] := producer_types view.
 have WB := EffectiveWriteIntent.EffectiveWriteIntent.wb_qualified_write view.
 set wb := (~~ is_zero (Store.acc (7875%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) &&
   (~~ is_zero (Store.acc (7921%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) in WB *.
 have Front : NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)
   (NutProof.ScoreboardClearMaskCone.ScoreboardClearMaskCone.frontier (Store.acc (8027%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) wb).
 { apply List.Forall_forall. move=> [id [typ word]] Member.
   cbn [NutProof.ScoreboardClearMaskCone.ScoreboardClearMaskCone.frontier List.In] in Member.
   repeat destruct Member as [Equal|Member]; try contradiction;
   inversion Equal; subst; cbn; split; try assumption; try reflexivity; wb_type. }
 have Protected := NutProof.ScoreboardClearMaskCone.ScoreboardClearMaskCone.protected_control choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)
   (Store.acc (8027%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) wb (wb_rd_width view) Nonzero Front (cone_equations view).
 by rewrite (clear_mask_in_view view) Protected.
Qed.
Print Assumptions clear_mask_in_view.
Print Assumptions clear_only_wb_destination.
Print Assumptions live_ex_same_destination_protects_clear.
End ScoreboardClearMask.
