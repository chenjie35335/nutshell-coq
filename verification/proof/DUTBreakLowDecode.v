From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane ActualSelectedNodeEquations ValueFlowCertificates ValueFlowTypedTargets DUTBreakLowDecodeBindings NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ParameterizedRFTransitionCone DecoderMaskSemantics UIntLowFields.
Module DUTBreakLowDecode.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result ValueFlowCertificates.ValueFlowCertificates.run_value_flow.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id typ :
 List.In (id,typ) DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.fields -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.canonical_fields. unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.checked_fields in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Lemma bit_word word : size word= 1 -> word=[:: ~~is_zero word].
Proof.
 move=>Size. destruct word as [|bit [|other tail]];cbn [size] in Size;try discriminate.
 destruct bit;reflexivity.
Qed.
Lemma cut_value_actual {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) row :
 List.In (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_statement row) (LoCircuit.LoCircuit.pending lo_module_0_stmts) -> DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_shape row=true ->
 TE.vtyp (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_source row) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 ->
 low 32 (Store.acc (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_source row) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=from_N 32 1048691 ->
 TE.vtyp (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_id row) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_type row /\
 Store.acc (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_id row) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_expected row.
Proof.
 move=>Member Shape SourceType Known.
 pose te:=ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_id row) (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_body row) Member.
 unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_shape in Shape. move/andP:Shape=>[Valid Expected]. move/eqP:Expected=>Expected.
 unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_value in Expected. unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_type.
 case Extract:(DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_extract row) in Valid Expected |- *.
 - rewrite /DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_body Extract in Node.
   have [Typed Saved]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_id row) _ Node Logic.eq_refl.
   cbn [LoFirrtl.type_of_fexpr] in Typed.
   change (Store.acc (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_id row) store=LoCircuit.LoCircuit.fit (Fuint (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_hi row-DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_lo row+1))
    (extract (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_hi row) (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_lo row) (Store.acc (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_source row) store))) in Saved.
   split;first exact Typed.
   rewrite Saved (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_extract _ _ _)).
   rewrite -(UIntLowFields.UIntLowFields.extract_low32 _ _ _ Valid) Known. exact Expected.
 - move/andP:Valid=>[Bound Size]. move/eqP:Size=>Size.
   have Wide:DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_width row<=64. { apply (leq_trans Bound). reflexivity. }
   rewrite /DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_body Extract in Node.
   have [Typed Saved]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node choices phase [::] te store
    (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_id row) (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_source row) 64 (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_width row) (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_mask row) Wide Size SourceType Node.
   split;first exact Typed.
   rewrite Saved ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (UIntLowFields.UIntLowFields.padded_mask_low32 _ _ _ Bound Size) Known. exact Expected.
Qed.
Theorem actual_values0 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 low 32 (Store.acc (48390%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=from_N 32 1048691 ->
 (TE.vtyp (50652%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\ Store.acc (50652%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=(zeros 7)) /\
 (TE.vtyp (50655%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\ Store.acc (50655%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=(from_nat 3 3)) /\
 (TE.vtyp (49900%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\ Store.acc (49900%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=(if ~~is_zero (Store.acc (49964%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) || ~~is_zero (Store.acc (48372%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) || ~~is_zero (Store.acc (48497%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) then zeros 64 else from_N 64 1)) /\
 (TE.vtyp (49910%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\ Store.acc (49910%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=([::true])).
Proof.
 move=>Known.
 pose te:=ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Nuorr:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (50661%num) _ ltac:(apply DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.pending;unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.statements;apply List.in_or_app;right;apply List.in_or_app;right;apply List.in_or_app;right;apply List.in_or_app;right;unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.tail_statements;do 1 right;left;reflexivity).
 have [Tuorr _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (50661%num) _ Nuorr Logic.eq_refl.
 change (TE.vtyp (50661%num) te=Fuint 1) in Tuorr.
 have Nfault:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (49964%num) _ ltac:(apply DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.pending;unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.statements;apply List.in_or_app;right;apply List.in_or_app;right;apply List.in_or_app;right;apply List.in_or_app;right;unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.tail_statements;do 0 right;left;reflexivity).
 have [Tfault Efault]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (49964%num) _ Nfault Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Tfault. rewrite Tuorr in Tfault.
 change (Store.acc (49964%num) store=LoCircuit.LoCircuit.fit (TE.vtyp (50661%num) te) (Store.acc (50661%num) store)) in Efault.
 rewrite Tuorr in Efault.
 have Wfault:Store.acc (49964%num) store=[:: ~~is_zero (Store.acc (49964%num) store)].
 { apply bit_word. by rewrite Efault ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 have Wire48372:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (48372%num) (46465%num) 1
 ltac:(apply DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.pending;unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.statements;apply List.in_or_app;right;apply List.in_or_app;right;apply List.in_or_app;right;apply List.in_or_app;right;unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.tail_statements;do 4 right;left;reflexivity) (field_type view (48372%num) (Fuint 1) ltac:(unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.fields;do 2 right;left;reflexivity)).
 have W48372:Store.acc (48372%num) store=[:: ~~is_zero (Store.acc (48372%num) store)].
 { apply bit_word. by rewrite Wire48372 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 have Wire48497:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (48497%num) (49925%num) 1
 ltac:(apply DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.pending;unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.statements;apply List.in_or_app;right;apply List.in_or_app;right;apply List.in_or_app;right;apply List.in_or_app;right;unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.tail_statements;do 5 right;left;reflexivity) (field_type view (48497%num) (Fuint 1) ltac:(unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.fields;do 3 right;left;reflexivity)).
 have W48497:Store.acc (48497%num) store=[:: ~~is_zero (Store.acc (48497%num) store)].
 { apply bit_word. by rewrite Wire48497 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 pose a:= ~~is_zero (Store.acc (49964%num) store). pose b:= ~~is_zero (Store.acc (48372%num) store). pose c:= ~~is_zero (Store.acc (48497%num) store).
 have CutFacts:List.Forall (fun row=>TE.vtyp (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_id row) te=DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_type row /\ Store.acc (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_id row) store=DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_expected row) DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.rows0.
 { apply List.Forall_forall. move=>row Member.
   have Shape:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.row_shapes0 Member.
   have Source:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.row_sources0 Member. move/eqP:Source=>Source.
   apply (cut_value_actual view row (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.row_pending0 _ Member) Shape).
   - by rewrite Source;exact (field_type view (48390%num) (Fuint 64) ltac:(unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.fields;do 0 right;left;reflexivity)).
   - by rewrite Source;exact Known. }
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.frontier0 a b c).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.frontier0. apply List.Forall_app. split.
   - apply List.Forall_forall. move=>field Member. apply List.in_map_iff in Member as [row [Same Member]]. subst field.
     exact ((proj1 (List.Forall_forall _ _) CutFacts) row Member).
   - constructor;first exact (conj Tfault Wfault).
     constructor;first exact (conj (field_type view (48372%num) (Fuint 1) ltac:(unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.fields;do 2 right;left;reflexivity)) W48372).
     constructor;first exact (conj (field_type view (48497%num) (Fuint 1) ltac:(unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.fields;do 3 right;left;reflexivity)) W48497). constructor. }
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.nodes0 DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.source_nodes0 DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.nodes_pending0.
 have Check50652:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.certificate0 a b c) ltac:(unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.targets0;do 0 right;left;reflexivity).
 have [T50652 E50652]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.frontier0 a b c) DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.nodes0 (50652%num) (Fuint 7) (zeros 7) choices phase [::] te store Front Facts Check50652.
 have Check50655:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.certificate0 a b c) ltac:(unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.targets0;do 1 right;left;reflexivity).
 have [T50655 E50655]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.frontier0 a b c) DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.nodes0 (50655%num) (Fuint 3) (from_nat 3 3) choices phase [::] te store Front Facts Check50655.
 have Check49900:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.certificate0 a b c) ltac:(unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.targets0;do 2 right;left;reflexivity).
 have [T49900 E49900]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.frontier0 a b c) DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.nodes0 (49900%num) (Fuint 64) (if a||b||c then zeros 64 else from_N 64 1) choices phase [::] te store Front Facts Check49900.
 have Check49910:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.certificate0 a b c) ltac:(unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.targets0;do 3 right;left;reflexivity).
 have [T49910 E49910]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.frontier0 a b c) DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.nodes0 (49910%num) (Fuint 1) ([::true]) choices phase [::] te store Front Facts Check49910.
 repeat split;assumption.
Qed.
Print Assumptions actual_values0.
Theorem actual_values1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 low 32 (Store.acc (48345%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=from_N 32 1048691 ->
 (TE.vtyp (49267%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\ Store.acc (49267%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=(zeros 7)) /\
 (TE.vtyp (49270%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\ Store.acc (49270%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=(from_nat 3 3)) /\
 (TE.vtyp (48514%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\ Store.acc (48514%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=(if ~~is_zero (Store.acc (48579%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) || ~~is_zero (Store.acc (48327%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) || ~~is_zero (Store.acc (48441%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) then zeros 64 else from_N 64 1)) /\
 (TE.vtyp (48524%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\ Store.acc (48524%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=([::true])).
Proof.
 move=>Known.
 pose te:=ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Nuorr:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (49276%num) _ ltac:(apply DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.pending;unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.statements;apply List.in_or_app;right;apply List.in_or_app;right;apply List.in_or_app;right;apply List.in_or_app;right;unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.tail_statements;do 3 right;left;reflexivity).
 have [Tuorr _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (49276%num) _ Nuorr Logic.eq_refl.
 change (TE.vtyp (49276%num) te=Fuint 1) in Tuorr.
 have Nfault:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (48579%num) _ ltac:(apply DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.pending;unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.statements;apply List.in_or_app;right;apply List.in_or_app;right;apply List.in_or_app;right;apply List.in_or_app;right;unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.tail_statements;do 2 right;left;reflexivity).
 have [Tfault Efault]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (48579%num) _ Nfault Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Tfault. rewrite Tuorr in Tfault.
 change (Store.acc (48579%num) store=LoCircuit.LoCircuit.fit (TE.vtyp (49276%num) te) (Store.acc (49276%num) store)) in Efault.
 rewrite Tuorr in Efault.
 have Wfault:Store.acc (48579%num) store=[:: ~~is_zero (Store.acc (48579%num) store)].
 { apply bit_word. by rewrite Efault ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 have Wire48327:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (48327%num) (46425%num) 1
 ltac:(apply DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.pending;unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.statements;apply List.in_or_app;right;apply List.in_or_app;right;apply List.in_or_app;right;apply List.in_or_app;right;unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.tail_statements;do 6 right;left;reflexivity) (field_type view (48327%num) (Fuint 1) ltac:(unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.fields;do 4 right;left;reflexivity)).
 have W48327:Store.acc (48327%num) store=[:: ~~is_zero (Store.acc (48327%num) store)].
 { apply bit_word. by rewrite Wire48327 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 have Wire48441:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (48441%num) (48539%num) 1
 ltac:(apply DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.pending;unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.statements;apply List.in_or_app;right;apply List.in_or_app;right;apply List.in_or_app;right;apply List.in_or_app;right;unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.tail_statements;do 7 right;left;reflexivity) (field_type view (48441%num) (Fuint 1) ltac:(unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.fields;do 5 right;left;reflexivity)).
 have W48441:Store.acc (48441%num) store=[:: ~~is_zero (Store.acc (48441%num) store)].
 { apply bit_word. by rewrite Wire48441 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 pose a:= ~~is_zero (Store.acc (48579%num) store). pose b:= ~~is_zero (Store.acc (48327%num) store). pose c:= ~~is_zero (Store.acc (48441%num) store).
 have CutFacts:List.Forall (fun row=>TE.vtyp (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_id row) te=DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_type row /\ Store.acc (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_id row) store=DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.cut_expected row) DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.rows1.
 { apply List.Forall_forall. move=>row Member.
   have Shape:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.row_shapes1 Member.
   have Source:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.row_sources1 Member. move/eqP:Source=>Source.
   apply (cut_value_actual view row (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.row_pending1 _ Member) Shape).
   - by rewrite Source;exact (field_type view (48345%num) (Fuint 64) ltac:(unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.fields;do 1 right;left;reflexivity)).
   - by rewrite Source;exact Known. }
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.frontier1 a b c).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.frontier1. apply List.Forall_app. split.
   - apply List.Forall_forall. move=>field Member. apply List.in_map_iff in Member as [row [Same Member]]. subst field.
     exact ((proj1 (List.Forall_forall _ _) CutFacts) row Member).
   - constructor;first exact (conj Tfault Wfault).
     constructor;first exact (conj (field_type view (48327%num) (Fuint 1) ltac:(unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.fields;do 4 right;left;reflexivity)) W48327).
     constructor;first exact (conj (field_type view (48441%num) (Fuint 1) ltac:(unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.fields;do 5 right;left;reflexivity)) W48441). constructor. }
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.nodes1 DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.source_nodes1 DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.nodes_pending1.
 have Check49267:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.certificate1 a b c) ltac:(unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.targets1;do 0 right;left;reflexivity).
 have [T49267 E49267]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.frontier1 a b c) DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.nodes1 (49267%num) (Fuint 7) (zeros 7) choices phase [::] te store Front Facts Check49267.
 have Check49270:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.certificate1 a b c) ltac:(unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.targets1;do 1 right;left;reflexivity).
 have [T49270 E49270]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.frontier1 a b c) DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.nodes1 (49270%num) (Fuint 3) (from_nat 3 3) choices phase [::] te store Front Facts Check49270.
 have Check48514:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.certificate1 a b c) ltac:(unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.targets1;do 2 right;left;reflexivity).
 have [T48514 E48514]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.frontier1 a b c) DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.nodes1 (48514%num) (Fuint 64) (if a||b||c then zeros 64 else from_N 64 1) choices phase [::] te store Front Facts Check48514.
 have Check48524:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.certificate1 a b c) ltac:(unfold DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.targets1;do 3 right;left;reflexivity).
 have [T48524 E48524]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound (DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.frontier1 a b c) DUTBreakLowDecodeBindings.DUTBreakLowDecodeBindings.nodes1 (48524%num) (Fuint 1) ([::true]) choices phase [::] te store Front Facts Check48524.
 repeat split;assumption.
Qed.
Print Assumptions actual_values1.
End DUTBreakLowDecode.
