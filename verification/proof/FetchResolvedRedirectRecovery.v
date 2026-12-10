From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require FetchSequentialPCStep FetchSequentialPCBindings FetchPCResetStallStep FetchRedirectCancellation IBFRedirectStateCancellation WBResolvedSuccessorOwner EXFunctionHistory ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module FetchResolvedRedirectRecovery.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module S:=FetchSequentialPCStep.FetchSequentialPCStep.
Module B:=FetchSequentialPCBindings.FetchSequentialPCBindings.
Module D:=WBResolvedSuccessorOwner.WBResolvedSuccessorOwner.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module F:=LoFormalExpr.LoFormalExpr.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=apply B.control_equation_pending;cbn[B.control_equation_statements List.In];tauto.
Ltac field:=apply B.field_type;cbn[B.fields List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma redirect_updates:
 Store.acc 46584%num(A.lane_store view)=[::true] ->Store.acc 51626%num(A.lane_store view)=[::true].
Proof.
 move=>Redirect.
 have[_ Control]:=P.node_legacy choices phase[::] _ _ 51626%num _
 (V.view_nodes view 51626%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 46584%num)(@Eref VarOrder.T 51654%num))ltac:(member))(erefl true).
 rewrite value_binary !P.value_ref in Control. cbn[LoFirrtl.type_of_fexpr]in Control.
 have TL:TE.vtyp 46584%num(V.view_types view)=Fuint 1 by field.
 have TR:TE.vtyp 51654%num(V.view_types view)=Fuint 1 by field.
 rewrite TL TR Redirect in Control.
 cbn[LoFirrtl.ebinop_op]in Control. rewrite !zext0 in Control.
 change(Store.acc 51626%num(A.lane_store view)=C.fit(Fuint 1)(orB[::true](Store.acc 51654%num(A.lane_store view))))in Control.
 have OrTrue word:C.fit(Fuint 1)(orB[::true]word)=[::true].
 { rewrite P.fit_uint_low. destruct word as[|b tail];first reflexivity.
   by rewrite orB_cons low_cons low0 orTb. }
 by rewrite Control OrTrue.
Qed.
End Actual.
(* A redirect is a recovery edge: actual update is internally forced, all
   younger frontend owners are cancelled, and stale physical IBF carry is
   disabled by the real state reset.  No fetch word alignment is required. *)
Theorem redirect_effect choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1)id frontend:
 is_zero(Store.acc 46594%num(A.lane_store before))=true ->
 Store.acc 46584%num(A.lane_store before)=[::true] ->
 Store.acc 51583%num(A.lane_store after)=C.fit(Fuint 39)(Store.acc 46586%num(A.lane_store before)) /\
 DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance id(A.lane_store before)frontend=None /\
 Store.acc 51294%num(C.next_registers(V.view_state before))=from_nat 2 0.
Proof.
 move=>Reset Redirect.
 have Active:is_zero(Store.acc 46584%num(A.lane_store before))=false by rewrite Redirect.
 have Update:=redirect_updates before Redirect.
 have First:=S.mux39 before 51576%num 46584%num 46586%num 51637%num ltac:(member)ltac:(field)ltac:(field).
 have Last:=S.mux39 before 51582%num 51626%num 51576%num 51583%num ltac:(member)ltac:(field)ltac:(field).
 split.
 - by rewrite(FetchPCResetStallStep.FetchPCResetStallStep.two_views choices p0 p1 older i0 s0 i1 s1 before after)Reset Last Update First Redirect !P.fit_idempotent.
 - exact(conj(FetchRedirectCancellation.FetchRedirectCancellation.redirect_cancels_frontend before id frontend Active)
   (IBFRedirectStateCancellation.IBFRedirectStateCancellation.redirect_next_idle before Active)).
Qed.
Theorem history_owner_recovery choices k older i0 s0 i1 s1 tokens origins
 (before:V.edge_view choices(F.Cycle k)older i0 s0)(after:V.edge_view choices(F.Cycle k.+1)s0 i1 s1)frontend:
 H.origin_history choices k s0 tokens origins ->
 is_zero(Store.acc 46594%num(A.lane_store before))=true ->
 Store.acc 46584%num(A.lane_store before)=[::true] ->
 exists slot,
 D.owner_of slot=T.wb_token tokens /\
 DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance k(A.lane_store before)frontend=None /\
 Store.acc 51294%num(C.next_registers(V.view_state before))=from_nat 2 0 /\
 forall entry,slot=Some entry ->
 exists id,id.+1=k /\D.captured_from choices id entry /\
 Store.acc 51583%num(A.lane_store after)=C.fit(Fuint 39)(D.resolved_successor entry).
Proof.
 move=>History Reset Redirect.
 have[slot[Owner Sources]]:=D.history_pending choices k s0 tokens origins History _ (V.view_root before).
 have[Next[Cancelled Idle]]:=redirect_effect choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 before after k frontend Reset Redirect.
 exists slot. split;first exact Owner. split;first exact Cancelled. split;first exact Idle.
 move=>entry At. have[id[Age[Origin Target]]]:=Sources entry At.
 exists id. split;first exact Age. split;first exact Origin.
 by rewrite Next Target.
Qed.
Print Assumptions redirect_effect.
Print Assumptions history_owner_recovery.
End FetchResolvedRedirectRecovery.
