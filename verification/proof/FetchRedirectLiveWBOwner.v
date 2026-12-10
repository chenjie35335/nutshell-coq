From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require FetchRedirectLiveWBTypes ReferenceRFActiveEffectBindings EffectiveWriteIntent FetchResolvedRedirectRecovery WBResolvedSuccessorOwner EXFunctionHistory EXWBCheckerTokenHistory EXWBCheckerTokenStep ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module FetchRedirectLiveWBOwner.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module F:=LoFormalExpr.LoFormalExpr.
Module D:=WBResolvedSuccessorOwner.WBResolvedSuccessorOwner.
Module R:=FetchResolvedRedirectRecovery.FetchResolvedRedirectRecovery.
Definition fields:seq(VarOrder.T*fgtyp):=[::(46584%num,Fuint 1);(1324%num,Fuint 1);(1323%num,Fuint 1);(8159%num,Fuint 1);(8609%num,Fuint 1);(7915%num,Fuint 1);(7921%num,Fuint 1)].
Definition statements:seq C.stmt:=[::lo_module_0_stmt_15582;lo_module_0_stmt_64544;lo_module_0_stmt_56334;lo_module_0_stmt_55869;lo_module_0_stmt_55739;lo_module_0_stmt_56561].
Definition positions:seq(nat*nat):=[::(121,94);(504,32);(440,14);(436,61);(435,59);(441,113)].
Lemma actual_rows:map ReferenceAddPathTypeMembers.reference_type_position_statement positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_positions:all ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filters:all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids.
Lemma pending st:List.In st statements->List.In st(C.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold C.pending. apply List.filter_In. split.
 - rewrite -actual_rows in Member. apply List.in_map_iff in Member as[pos[Equal In]]. subst st.
   exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member pos(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ valid_positions In)).
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filters Member).
Qed.
Lemma field_type{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)fields->TE.vtyp id(V.view_types view)=typ.
Proof. exact(FetchRedirectLiveWBTypes.FetchRedirectLiveWBTypes.field_type view id typ). Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=apply pending;cbn[statements List.In];tauto.
Ltac typ:=apply field_type;cbn[fields List.In];tauto.
Theorem actual_redirect_valid{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 46584%num(A.lane_store view)=[::true] ->T.active(A.lane_store view)7921%num=true.
Proof.
 move=>Redirect.
 have[raw Raw]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 7915%num 7556%num ltac:(member)ltac:(typ).
 have Gate:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 8609%num 7915%num 7921%num raw(T.active(A.lane_store view)7921%num)ltac:(member)ltac:(typ)ltac:(typ)Raw(T.wb_valid_boolean view).
 have Route:Store.acc 46584%num(A.lane_store view)=C.fit(Fuint 1)(Store.acc 8609%num(A.lane_store view)).
 { rewrite(A.lane_reference_connection view 46584%num 1324%num 1 ltac:(member)ltac:(typ))
   (A.lane_reference_connection view 1324%num 1323%num 1 ltac:(member)ltac:(typ))
   (A.lane_reference_connection view 1323%num 8159%num 1 ltac:(member)ltac:(typ))
   (A.lane_reference_connection view 8159%num 8609%num 1 ltac:(member)ltac:(typ))!P.fit_idempotent. reflexivity. }
 rewrite Route Gate in Redirect.
 destruct raw;case Active:(T.active(A.lane_store view)7921%num)in Redirect;try discriminate Redirect;exact Active.
Qed.
Theorem history_valid choices k states tokens origins:
 H.origin_history choices k states tokens origins ->forall root,C.state_at[::]states=Some root ->T.slot_validity(C.current_values root)tokens.
Proof.
 move=>History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate|
 k older i0 s0 i1 s1 tokens origins before after History IH Evaluate];move=>root Root.
 - have Same:root=V.view_state view.
   { have Other:=V.view_root view. rewrite Root in Other. exact(Some_inj Other). } subst root.
   exact(EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.first_slot_validity choices initial_inputs initial k inputs states view Initialize).
 - have Same:root=V.view_state after.
   { have Other:=V.view_root after. rewrite Root in Other. exact(Some_inj Other). } subst root.
   exact(T.advance_preserves_slot_validity choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 before after k tokens(IH _ (V.view_root before))).
Qed.
(* Redirect cannot arise from an empty WB ghost slot: actual valid is part of
   its driver.  This eliminates the None residual internally for every actual
   initialized history, including stalls, faults and arbitrary prior resets. *)
Theorem recover_live_owner choices k older i0 s0 i1 s1 tokens origins
 (before:V.edge_view choices(F.Cycle k)older i0 s0)(after:V.edge_view choices(F.Cycle k.+1)s0 i1 s1)frontend:
 H.origin_history choices k s0 tokens origins ->
 is_zero(Store.acc 46594%num(A.lane_store before))=true ->
 Store.acc 46584%num(A.lane_store before)=[::true] ->
 exists entry id,
 T.wb_token tokens=Some(D.owner entry) /\id.+1=k /\D.captured_from choices id entry /\
 Store.acc 51583%num(A.lane_store after)=C.fit(Fuint 39)(D.resolved_successor entry) /\
 DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance k(A.lane_store before)frontend=None /\
 Store.acc 51294%num(C.next_registers(V.view_state before))=from_nat 2 0.
Proof.
 move=>History Reset Redirect.
 have WBValid:=actual_redirect_valid before Redirect.
 have[_[Valid _]]:=history_valid choices k s0 tokens origins History _ (V.view_root before).
 have[slot[Owner[Cancel[Idle Sources]]]]:=R.history_owner_recovery choices k older i0 s0 i1 s1 tokens origins before after frontend History Reset Redirect.
 destruct slot as[entry|].
 - have[id[Age[Origin Target]]]:=Sources entry Logic.eq_refl.
   exists entry,id. split;first exact(Logic.eq_sym Owner). split;first exact Age. split;first exact Origin.
   exact(conj Target(conj Cancel Idle)).
 - change(None=T.wb_token tokens)in Owner. rewrite -Owner WBValid in Valid. discriminate Valid.
Qed.
Print Assumptions actual_redirect_valid.
Print Assumptions history_valid.
Print Assumptions recover_live_owner.
End FetchRedirectLiveWBOwner.
