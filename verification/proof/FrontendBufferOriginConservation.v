From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendBufferReadyBindings FrontendBufferReadyControl FrontendCFQueueHandshake FrontendDecoderSourceLedger IMPCJointInvariantDraft ReferenceImmediateMuxSemantics EffectiveWriteIntent.
Module FrontendBufferOriginConservation.
Module B:=FrontendBufferReadyBindings.FrontendBufferReadyBindings.
Module T:=FrontendBufferReadyControl.FrontendBufferReadyControl.
Module R:=DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.
Module F:=DUTFrontendPipelineFields.DUTFrontendPipelineFields.
Module H:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module L:=FrontendDecoderSourceLedger.FrontendDecoderSourceLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module E:=EffectiveWriteIntent.EffectiveWriteIntent.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac typed:=apply B.field_type;cbn[B.typed_fields List.In];tauto.
Ltac pending:=apply B.statement_pending;cbn[B.statements List.In];tauto.
Ltac route:=apply R.reference;cbn[R.statements R.typed_fields List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma actual_ready old:
 Store.acc 46314%num(A.lane_store view)=[::old] ->
 exists down gate,
 Store.acc 47257%num(A.lane_store view)=[::down&&old] /\
 Store.acc 46489%num(A.lane_store view)=[:: ~~old||(down&&old&&gate)].
Proof.
 move=>Old.
 have C0:Store.acc 46484%num(A.lane_store view)=C.fit(Fuint 1)(Store.acc 46314%num(A.lane_store view)) by route.
 have C1:Store.acc 48391%num(A.lane_store view)=C.fit(Fuint 1)(Store.acc 46484%num(A.lane_store view)) by route.
 have C2:Store.acc 48505%num(A.lane_store view)=C.fit(Fuint 1)(Store.acc 48391%num(A.lane_store view)) by route.
 have Valid:Store.acc 48391%num(A.lane_store view)=[::old] by rewrite C1 C0 Old;destruct old.
 have Valid2:Store.acc 48505%num(A.lane_store view)=[::old] by rewrite C2 Valid;destruct old.
 have[down Down]:=E.connection_bit view 46404%num 1332%num FrontendCFQueueHandshake.FrontendCFQueueHandshake.ready_pending ltac:(typed).
 have DownRoute:=A.lane_reference_connection view 48351%num 46404%num 1 ltac:(pending)ltac:(typed).
 have Down2:Store.acc 48351%num(A.lane_store view)=[::down] by rewrite DownRoute Down;destruct down.
 have[GateType _]:=V.view_nodes view 49977%num (@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 49964%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(pending).
 change(TE.vtyp 49977%num(V.view_types view)=Fuint 1)in GateType.
 have[gate Gate]:=E.node_bit view 49977%num _ ltac:(pending)GateType.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(V.view_types view)(A.lane_store view)(T.frontier old down gate).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,T.frontier.
   apply List.Forall_cons;[split;[typed|exact Valid]|].
   apply List.Forall_cons;[split;[typed|exact Down2]|].
   apply List.Forall_cons;[split;[typed|exact Valid2]|].
   apply List.Forall_cons;[exact(conj GateType Gate)|constructor]. }
 have Value:=T.actual_value view old down gate Front.
 have Ready0:=A.lane_reference_connection view 48507%num 49926%num 1 ltac:(pending)ltac:(typed).
 have Ready1:=A.lane_reference_connection view 46489%num 48507%num 1 ltac:(pending)ltac:(typed).
 have Input:=R.input_valid view.
 have ConsumeValid:Store.acc 46711%num(A.lane_store view)=[::old].
 { rewrite(FrontendCFQueueHandshake.FrontendCFQueueHandshake.same_input_valid view)Input Old. by destruct old. }
 have Fire:=E.band_value view 47257%num 46404%num 46711%num down old
 ltac:(apply F.statement_pending;cbn[F.statements List.In];tauto)
 ltac:(apply F.field_type;cbn[F.typed_fields List.In];tauto)
 ltac:(apply F.field_type;cbn[F.typed_fields List.In];tauto) Down ConsumeValid.
 exists down,gate. split;first exact Fire.
 rewrite Ready1 Ready0 Value. by destruct old,down,gate.
Qed.
Theorem actual_conservation k entry
 (facts:DUTQueuePointerFacts.DUTQueuePointerFacts.pointer_facts(A.lane_store view)):
 H.correspondence(A.lane_store view)entry ->
 is_zero(Store.acc 1343%num(A.lane_store view))=true ->
 is_zero(Store.acc 47254%num(A.lane_store view))=true ->
 (if is_zero(Store.acc 2225%num(A.lane_store view))then[::]else[::entry])++
 J.buffered_origins(H.advance k(A.lane_store view)entry)=
 J.buffered_origins entry++
 (if is_zero(Store.acc 47215%num(A.lane_store view))then[::]else[::Some(k,A.lane_store view)]).
Proof.
 move=>[Old Word]Reset Clear.
 have[down[gate[Fire Ready]]]:=actual_ready(H.occupied entry)Old.
 have[iv[ready[consume[flush[reset[Front ResetWord]]]]]]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.actual_frontier view(H.occupied entry)Old.
 have ReadyField:=DUTFrontendPipelineStep.DUTFrontendPipelineStep.field_fact _ _ _ 46489%num(Fuint 1)[::ready]Front ltac:(cbn[DUTFrontendPipelineControl.DUTFrontendPipelineControl.frontier List.In];tauto).
 have Capture:=DUTFrontendPipelineControl.DUTFrontendPipelineControl.control_value choices phase[::]_ _ (H.occupied entry)iv ready consume flush 47215%num(Fuint 1)[::iv&&ready]Front (DUTFrontendPipelineControlView.DUTFrontendPipelineControlView.actual_equations _ _ _ _ _ view)ltac:(cbn[DUTFrontendPipelineControl.DUTFrontendPipelineControl.targets List.In];tauto).
 have ReadyEq:ready= ~~H.occupied entry||(down&&H.occupied entry&&gate).
 { rewrite(proj2 ReadyField)in Ready. by injection Ready. }
 have Enqueue:=FrontendCFQueueHandshake.FrontendCFQueueHandshake.actual_fire_equals_enqueue view facts.
 rewrite -Enqueue /H.advance Reset Clear Fire (proj2 Capture) ReadyEq !H.singleton_zero.
 destruct entry as[[id store]|];destruct down,gate,iv;reflexivity.
Qed.
End Actual.
Theorem actual_flow choices initial whole current entry last origins items sources:
 L.flow choices initial whole current entry last origins items sources ->
 is_zero(Store.acc 1343%num(A.lane_store(P.actual choices current)))=true ->
 is_zero(Store.acc 47254%num(A.lane_store(P.actual choices current)))=true ->
 (if is_zero(Store.acc 2225%num(A.lane_store(P.actual choices current)))then[::]else[::entry])++
 J.buffered_origins(H.advance(P.cycle choices current)(A.lane_store(P.actual choices current))entry)=
 J.buffered_origins entry++
 (if is_zero(Store.acc 47215%num(A.lane_store(P.actual choices current)))then[::]else[::Some(P.cycle choices current,A.lane_store(P.actual choices current))]).
Proof.
 move=>Flow Reset Clear. have[Frontend Decoder]:=L.histories _ _ _ _ _ _ _ _ _ Flow.
 have[History _]:=FrontendCFConsumeOrder.FrontendCFConsumeOrder.flow_facts _ _ _ _ _ _ Frontend.
 have Corr:=H.history_correspondence _ _ _ _ History _ (V.view_root(P.actual choices current)).
 exact(actual_conservation(P.actual choices current)(P.cycle choices current)entry(DUTDecoderFIFOExecution.DUTDecoderFIFOExecution.pointer_facts _ _ _ _ _ _ Decoder)Corr Reset Clear).
Qed.
Print Assumptions actual_flow.
End FrontendBufferOriginConservation.
