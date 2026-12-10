From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts FastLoSegments NutCoreSegmentCertificates.
From NutProof Require PipelineEmptyWBNoFlushBindings BooleanNodeZero.
From NutProof Require IMPCJointInvariantDraft FrontendDecoderOwnerLedger DUTIssueCaptureProgress IMNoExceptionSelectedArithmeticWB EXTokenHistoryValidity EXWBCheckerOrderedHistory.
Module FrontendBackendSlotOriginConservation.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.control_equation_pending; cbn[PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.control_equation_statements List.In];tauto.
Lemma no_redirect_flush {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 8381%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof. move=>NoRedirect.
 have T46599:TE.vtyp 46599%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4.
 { apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.initial_46599.
 - exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.frame_46599. }
 have T1861:TE.vtyp 1861%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4.
 { apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.initial_1861.
 - exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.frame_1861. }
 have T1072:TE.vtyp 1072%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
 { apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.initial_1072.
 - exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.frame_1072. }
 have T7951:TE.vtyp 7951%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.initial_7951.
 - exact PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.frame_7951. }
 have E46599:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46599%num 51585%num 4 ltac:(member) T46599.
 have E1861:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1861%num 46599%num 4 ltac:(member) T1861.
 have E1072:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1072%num 1071%num 2 ltac:(member) T1072.
 have E7951:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7951%num 7950%num 1 ltac:(member) T7951.
 have [_ [w51585 [Eval51585 E51585]]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51585%num (@Emux VarOrder.T (@Eref VarOrder.T 46584%num)(@Econst VarOrder.T(Fuint 4)[::true;true;true;true])(@Econst VarOrder.T(Fuint 1)[::false])) ltac:(member).
 change (Some (if ~~ is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) then [::true;true;true;true] else [::false;false;false;false])=Some w51585) in Eval51585.
 have Equal51585:=Some_inj Eval51585. subst w51585.
 change (Store.acc 51585%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 4)(if ~~ is_zero(Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) then [::true;true;true;true] else [::false;false;false;false])) in E51585.
 have [_ [w1071 [Eval1071 E1071]]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1071%num (@Eprim_unop VarOrder.T(Uextr 3 2)(@Eref VarOrder.T 1861%num)) ltac:(member).
 change (Some (extract 3 2(Store.acc 1861%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=Some w1071) in Eval1071.
 have Equal1071:=Some_inj Eval1071. subst w1071.
 change (Store.acc 1071%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 2)(extract 3 2(Store.acc 1861%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))) in E1071.
 have [_ [w7950 [Eval7950 E7950]]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7950%num (@Eprim_unop VarOrder.T(Uextr 1 1)(@Eref VarOrder.T 1072%num)) ltac:(member).
 change (Some (extract 1 1(Store.acc 1072%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=Some w7950) in Eval7950.
 have Equal7950:=Some_inj Eval7950. subst w7950.
 change (Store.acc 7950%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 1 1(Store.acc 1072%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))) in E7950.
 have [_ [w8381 [Eval8381 E8381]]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8381%num (@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T 1072%num)) ltac:(member).
 change (Some (extract 0 0(Store.acc 1072%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=Some w8381) in Eval8381.
 have Equal8381:=Some_inj Eval8381. subst w8381.
 change (Store.acc 8381%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 0 0(Store.acc 1072%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))) in E8381.
 have [_ [w8320 [Eval8320 E8320]]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8320%num (@Eprim_unop VarOrder.T(Uextr 1 1)(@Eref VarOrder.T 1072%num)) ltac:(member).
 change (Some (extract 1 1(Store.acc 1072%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=Some w8320) in Eval8320.
 have Equal8320:=Some_inj Eval8320. subst w8320.
 change (Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 1 1(Store.acc 1072%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))) in E8320.
 rewrite E7951 E7950 E8381 E8320 E1072 E1071 E1861 E46599 E51585 NoRedirect.
 repeat split; reflexivity.
Qed.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module Trace:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module Order:=EXWBCheckerTokenOrder.EXWBCheckerTokenOrder.
Definition issued(s:Store.t)(source:J.PH.origin):seq J.PH.origin:=
 if is_zero(Store.acc 8324%num s)then[::]else[::source].
Lemma actual_origin choices initial whole current records:
 S.execution choices initial whole current records ->
 H.origin_history choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current).
Proof.
 move=>Past. have Actual:=S.actual_execution choices initial whole current records Past.
 have Tr:=EF.projects_trace Q.LoadQueue choices initial whole(P.cycle choices current)(P.previous choices current)(P.inputs choices current)(P.states choices current)(P.actual choices current)(P.tokens choices current)(P.stores choices current)(P.entry choices current)(P.labels choices current)(P.cache choices current)(P.query choices current)(P.output choices current)Actual.
 have Pipeline:=Trace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ Tr.
 exact(EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline).
Qed.
Theorem actual_update choices initial whole current records owners source:
 S.execution choices initial whole current records ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices current)))=true ->
 is_zero(Store.acc 46584%num(A.lane_store(P.actual choices current)))=true ->
 let s:=A.lane_store(P.actual choices current)in
 let nextowners:=G.record(P.cycle choices current)s source owners in
 let nexttokens:=T.advance_tokens(P.cycle choices current)s(P.tokens choices current)in
 J.slot_origins nextowners(T.wb_token nexttokens)++J.slot_origins nextowners(T.ex_token nexttokens)=
 J.slot_origins owners(T.ex_token(P.tokens choices current))++issued s source.
Proof.
 move=>Past Reset NoRedirect.
 have Origin:=actual_origin _ _ _ _ _ Past.
 have Tokens:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)Origin.
 have[Valid _]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)Tokens _ (V.view_root(P.actual choices current)).
 have[last[_[Age _]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)Tokens.
 have[_[IssueFlush EXFlush]]:=no_redirect_flush(P.actual choices current)NoRedirect.
 have Handshake:forall owner,T.ex_token(P.tokens choices current)=Some owner ->is_zero(Store.acc 8324%num(A.lane_store(P.actual choices current)))=false ->is_zero(Store.acc 8256%num(A.lane_store(P.actual choices current)))=false.
 { move=>owner Slot Issue. apply(DUTIssueCaptureProgress.ICP.issue_capture_with_live_ex_advances_wb _ _ _ _ _(P.actual choices current)Issue).
   rewrite Slot /T.occupied /T.active in Valid. by case Zero:(is_zero(Store.acc 8009%num(A.lane_store(P.actual choices current))))in Valid|-*. }
 cbn zeta. rewrite /T.advance_tokens Reset IssueFlush EXFlush /=.
 case Slot:(T.ex_token(P.tokens choices current))=>[owner|].
 - have Fresh:Nat.eqb owner(P.cycle choices current)=false.
   { rewrite Slot in Age. apply Nat.eqb_neq. unfold Order.bounded in Age. lia. }
   case Issue:(is_zero(Store.acc 8324%num(A.lane_store(P.actual choices current)))).
   + rewrite /issued Issue /J.slot_origins /G.record Issue. by case Consume:(is_zero(Store.acc 8256%num(A.lane_store(P.actual choices current)))).
   + have Consume:=Handshake owner Slot Issue.
     rewrite Consume /issued Issue /J.slot_origins /G.record Issue. cbn [negb]. rewrite Fresh Nat.eqb_refl. reflexivity.
 - rewrite /J.slot_origins. case Issue:(is_zero(Store.acc 8324%num(A.lane_store(P.actual choices current))));rewrite /issued Issue /G.record Issue;case Consume:(is_zero(Store.acc 8256%num(A.lane_store(P.actual choices current))));rewrite ?Nat.eqb_refl;reflexivity.
Qed.
Theorem actual_link choices initial whole before after records entry last origins items sources owners:
 S.execution choices initial whole before records ->
 G.flow choices initial whole before entry last origins items sources owners ->
 P.link Q.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->
 is_zero(Store.acc 46584%num(A.lane_store(P.actual choices before)))=true ->
 let s:=A.lane_store(P.actual choices before)in
 let source:=G.selected origins sources s in
 let nextowners:=G.record(P.cycle choices before)s source owners in
 J.slot_origins nextowners(T.wb_token(P.tokens choices after))++J.slot_origins nextowners(T.ex_token(P.tokens choices after))=
 J.slot_origins owners(T.ex_token(P.tokens choices before))++issued s source.
Proof.
 move=>Past Flow Link Reset NoRedirect.
 have Update:P.tokens choices after=T.advance_tokens(P.cycle choices before)(A.lane_store(P.actual choices before))(P.tokens choices before)by destruct Link;reflexivity.
 cbn zeta. rewrite Update. exact(actual_update _ _ _ _ _ _ _ Past Reset NoRedirect).
Qed.
End FrontendBackendSlotOriginConservation.
