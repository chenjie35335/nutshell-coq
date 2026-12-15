From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require FetchSequentialPCStep FetchSequentialPCBindings FetchPCResetStallStep FetchRedirectCancellation IBFRedirectStateCancellation WBResolvedSuccessorOwner EXFunctionHistory ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module FetchResolvedRedirectRecovery.










Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.control_equation_pending;cbn[NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.control_equation_statements List.In];tauto.
Ltac field:=apply NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.field_type;cbn[NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.fields List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma redirect_updates:
 Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc 51626%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Redirect.
 have[_ Control]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51626%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51626%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 46584%num)(@Eref VarOrder.T 51654%num))ltac:(member))(erefl true).
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Control. cbn[LoFirrtl.type_of_fexpr]in Control.
 have TL:TE.vtyp 46584%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 have TR:TE.vtyp 51654%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite TL TR Redirect in Control.
 cbn[LoFirrtl.ebinop_op]in Control. rewrite !zext0 in Control.
 change(Store.acc 51626%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(orB[::true](Store.acc 51654%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Control.
 have OrTrue word:firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(orB[::true]word)=[::true].
 { rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. destruct word as[|b tail];first reflexivity.
   by rewrite orB_cons low_cons low0 orTb. }
 by rewrite Control OrTrue.
Qed.
End Actual.
(* A redirect is a recovery edge: actual update is internally forced, all
   younger frontend owners are cancelled, and stale physical IBF carry is
   disabled by the real state reset.  No fetch word alignment is required. *)
Theorem redirect_effect choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)id frontend:
 is_zero(Store.acc 46594%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] ->
 Store.acc 51583%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 46586%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)) /\
 DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance id(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)frontend=None /\
 Store.acc 51294%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before))=from_nat 2 0.
Proof.
 move=>Reset Redirect.
 have Active:is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=false by rewrite Redirect.
 have Update:=redirect_updates before Redirect.
 have First:=NutProof.FetchSequentialPCStep.FetchSequentialPCStep.mux39 before 51576%num 46584%num 46586%num 51637%num ltac:(member)ltac:(field)ltac:(field).
 have Last:=NutProof.FetchSequentialPCStep.FetchSequentialPCStep.mux39 before 51582%num 51626%num 51576%num 51583%num ltac:(member)ltac:(field)ltac:(field).
 split.
 - by rewrite(FetchPCResetStallStep.FetchPCResetStallStep.two_views choices p0 p1 older i0 s0 i1 s1 before after)Reset Last Update First Redirect !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 - exact(conj(FetchRedirectCancellation.FetchRedirectCancellation.redirect_cancels_frontend before id frontend Active)
   (IBFRedirectStateCancellation.IBFRedirectStateCancellation.redirect_next_idle before Active)).
Qed.
Theorem history_owner_recovery choices k older i0 s0 i1 s1 tokens origins
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)frontend:
 NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens origins ->
 is_zero(Store.acc 46594%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] ->
 exists slot,
 NutProof.WBResolvedSuccessorOwner.WBResolvedSuccessorOwner.owner_of slot=NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens /\
 DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)frontend=None /\
 Store.acc 51294%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before))=from_nat 2 0 /\
 forall entry,slot=Some entry ->
 exists id,id.+1=k /\NutProof.WBResolvedSuccessorOwner.WBResolvedSuccessorOwner.captured_from choices id entry /\
 Store.acc 51583%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(NutProof.WBResolvedSuccessorOwner.WBResolvedSuccessorOwner.resolved_successor entry).
Proof.
 move=>History Reset Redirect.
 have[slot[Owner Sources]]:=NutProof.WBResolvedSuccessorOwner.WBResolvedSuccessorOwner.history_pending choices k s0 tokens origins History _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before).
 have[Next[Cancelled Idle]]:=redirect_effect choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after k frontend Reset Redirect.
 exists slot. split;first exact Owner. split;first exact Cancelled. split;first exact Idle.
 move=>entry At. have[id[Age[Origin Target]]]:=Sources entry At.
 exists id. split;first exact Age. split;first exact Origin.
 by rewrite Next Target.
Qed.
Print Assumptions redirect_effect.
Print Assumptions history_owner_recovery.
End FetchResolvedRedirectRecovery.
