From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone LoExpressionFacts EXValidFields EXValidBindings EXWBCheckerTokenStep MscratchWriteOwnerBindings MscratchWriteOwnerZero.
Module MscratchWriteOwner.


Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.pending;
 cbn [MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.statements List.In]; tauto.
Lemma node_band_zero_left {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink left right :
 List.In (@Snode VarOrder.T sink (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T left) (@Eref VarOrder.T right))) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 is_zero (Store.acc left (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true ->
 is_zero (Store.acc sink (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true.
Proof.
 move=> Member Zero.
 have [_ Saved] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ sink _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ Member) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Saved.
 rewrite Saved. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
 exact (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_left _ _ _ _ Zero).
Qed.
Lemma node_ref_zero {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source :
 List.In (@Snode VarOrder.T sink (@Eref VarOrder.T source)) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 is_zero (Store.acc source (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true ->
 is_zero (Store.acc sink (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true.
Proof.
 move=> Member Zero.
 have [_ Saved] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ sink _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ Member) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Saved.
 rewrite Saved. exact (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ Zero).
Qed.
Lemma connection_ref_zero {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source :
 List.In (@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 is_zero (Store.acc source (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true ->
 is_zero (Store.acc sink (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true.
Proof.
 move=> Member Zero. have [word [Value Saved]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view sink (@Eref VarOrder.T source) Member.
 change (Some (Store.acc source (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=Some word) in Value.
 have Equal:=Some_inj Value. rewrite -Equal in Saved.
 rewrite Saved. exact (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ Zero).
Qed.
Lemma invalid_ex_disables_write {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (8009%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true ->
 is_zero (Store.acc (43834%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true.
Proof.
 move=> Invalid.
 have [T41814 _] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41814%num)
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7967%num)) (@Econst VarOrder.T (Fuint 2) [::true;true])) ltac:(member).
 change (TE.vtyp (41814%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T41814.
 have T8009:=EXValidFields.EXValidFields.control_type view (8009%num) 1
 ltac:(cbn [EXValidBindings.EXValidBindings.control_frontier List.In]; tauto).
 have [_ Saved] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (41813%num) _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41813%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41814%num)) (@Eref VarOrder.T (8009%num))) ltac:(member)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Saved.
 cbn [LoFirrtl.type_of_fexpr] in Saved. rewrite T41814 T8009 in Saved.
 have Z41813:is_zero (Store.acc (41813%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true.
 { rewrite Saved. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
   exact (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right _ _ _ _ Invalid). }
 have Z41788:=node_band_zero_left view (41788%num) (41813%num) (41812%num) ltac:(member) Z41813.
 have Z41542:=node_ref_zero view (41542%num) (41788%num) ltac:(member) Z41788.
 have Z41543:=connection_ref_zero view (41543%num) (41542%num) ltac:(member) Z41542.
 have Z44042:=node_band_zero_left view (44042%num) (41543%num) (44045%num) ltac:(member) Z41543.
 have Z44040:=node_band_zero_left view (44040%num) (44042%num) (44041%num) ltac:(member) Z44042.
 have Z43314:=node_band_zero_left view (43314%num) (44040%num) (44039%num) ltac:(member) Z44040.
 have Z43804:=node_band_zero_left view (43804%num) (43314%num) (44026%num) ltac:(member) Z43314.
 exact (node_band_zero_left view (43834%num) (43804%num) (43839%num) ltac:(member) Z43804).
Qed.
Theorem actual_write_has_ex_owner {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) tokens :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) tokens ->
 is_zero (Store.acc (43834%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 exists id, EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id.
Proof.
 move=> [EX Other] Active.
 destruct (EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens) as [id|] eqn:Owner.
 - exists id. reflexivity.
 - unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied, EXWBCheckerTokenStep.EXWBCheckerTokenStep.active in EX.
   have Invalid:is_zero (Store.acc (8009%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true.
   { destruct (is_zero (Store.acc (8009%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))) eqn:Z; [reflexivity|discriminate EX]. }
   have Disabled:=invalid_ex_disables_write view Invalid. rewrite Disabled in Active. discriminate Active.
Qed.
Print Assumptions invalid_ex_disables_write.
Print Assumptions actual_write_has_ex_owner.
End MscratchWriteOwner.
