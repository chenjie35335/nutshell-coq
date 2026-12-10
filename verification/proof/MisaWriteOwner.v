From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView MscratchWriteOwnerSignal MscratchWriteOwnerBindings MscratchWriteOwnerZero MisaActualWriteBindings EXValidFields EXValidBindings EXWBCheckerTokenStep ParameterizedRFTransitionCone LoExpressionFacts.
Module MisaWriteOwner.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module S:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.
Module B:=MscratchWriteOwnerBindings.MscratchWriteOwnerBindings.
Module W:=MisaActualWriteBindings.MisaActualWriteBindings.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac owner_member:=apply B.pending;cbn [B.statements List.In];tauto.
Lemma invalid_ex_disables_write {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (8009%num) (C.current_values (V.view_state view)))=true ->
 is_zero (Store.acc (43903%num) (C.current_values (V.view_state view)))=true.
Proof.
 move=> Invalid.
 have [T41814 _] := V.view_nodes view (41814%num)
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7967%num)) (@Econst VarOrder.T (Fuint 2) [::true;true])) ltac:(owner_member).
 change (TE.vtyp (41814%num) (V.view_types view)=Fuint 1) in T41814.
 have T8009:=EXValidFields.EXValidFields.control_type view (8009%num) 1
 ltac:(cbn [EXValidBindings.EXValidBindings.control_frontier List.In]; tauto).
 have [_ Saved] := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (41813%num) _
 (V.view_nodes view (41813%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41814%num)) (@Eref VarOrder.T (8009%num))) ltac:(owner_member)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Saved.
 cbn [LoFirrtl.type_of_fexpr] in Saved. rewrite T41814 T8009 in Saved.
 have Z41813:is_zero (Store.acc (41813%num) (C.current_values (V.view_state view)))=true.
 { rewrite Saved. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
   exact (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right _ _ _ _ Invalid). }
 have Z41788:=S.node_band_zero_left view (41788%num) (41813%num) (41812%num) ltac:(owner_member) Z41813.
 have Z41542:=S.node_ref_zero view (41542%num) (41788%num) ltac:(owner_member) Z41788.
 have Z41543:=S.connection_ref_zero view (41543%num) (41542%num) ltac:(owner_member) Z41542.
 have Z44042:=S.node_band_zero_left view (44042%num) (41543%num) (44045%num) ltac:(owner_member) Z41543.
 have Z44040:=S.node_band_zero_left view (44040%num) (44042%num) (44041%num) ltac:(owner_member) Z44042.
 have Z43314:=S.node_band_zero_left view (43314%num) (44040%num) (44039%num) ltac:(owner_member) Z44040.
 have Z43804:=S.node_band_zero_left view (43804%num) (43314%num) (44026%num) ltac:(owner_member) Z43314.
 exact (S.node_band_zero_left view (43903%num) (43804%num) (43908%num)
 ltac:(apply W.pending;unfold W.statements;do 16 right;left;reflexivity) Z43804).
Qed.
Theorem actual_write_has_ex_owner {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) tokens :
 T.slot_validity (C.current_values (V.view_state view)) tokens ->
 is_zero (Store.acc (43903%num) (C.current_values (V.view_state view)))=false ->
 exists id, T.ex_token tokens=Some id.
Proof.
 move=> [EX Other] Active. destruct (T.ex_token tokens) as [id|] eqn:Owner.
 - exists id. reflexivity.
 - unfold T.occupied,T.active in EX.
   have Invalid:is_zero (Store.acc (8009%num) (C.current_values (V.view_state view)))=true.
   { destruct (is_zero (Store.acc (8009%num) (C.current_values (V.view_state view)))) eqn:Zero;first reflexivity. discriminate EX. }
   have Disabled:=invalid_ex_disables_write view Invalid. by rewrite Disabled in Active.
Qed.
Print Assumptions invalid_ex_disables_write.
Print Assumptions actual_write_has_ex_owner.
End MisaWriteOwner.
