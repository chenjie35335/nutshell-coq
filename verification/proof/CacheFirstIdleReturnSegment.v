From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFWaitingFirstConsumer CacheFakeActualStateWidth CacheFakeActualIdleInverse ReferenceImmediateMuxSemantics CacheFakeProtocolInitialization.
Module CacheFirstIdleReturnSegment.









Definition idle choices(point:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=Store.acc 5591%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point))=zeros 3.
Theorem return_edge choices initial whole first current:
 NutProof.IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole first current ->~idle choices first ->idle choices current ->
 exists before after records,NutProof.IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole first before /\NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after /\
 NutProof.IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole after current /\~idle choices before /\idle choices after.
Proof.
 move=>Segment. induction Segment as[current records Run|first before after records Segment IH Run Link Eval];move=>NonIdle Idle.
 - exfalso. exact(NonIdle Idle).
 - case WasIdle:(Store.acc 5591%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))==zeros 3).
   + have[edge[successor[oldrecords[Prefix[Past[Step[Suffix[NotIdle NowIdle]]]]]]]]:=IH NonIdle(elimT eqP WasIdle).
     exists edge,successor,oldrecords. split;first exact Prefix. split;first exact Past. split;first exact Step.
     split;last exact(conj NotIdle NowIdle).
     exact(NutProof.IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.followed choices initial whole successor before after records Suffix Run Link Eval).
   + have WasNotIdle:~idle choices before.
     { move=>Eq. have Test:(Store.acc 5591%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))==zeros 3)=true by apply/eqP;exact Eq.
       rewrite WasIdle in Test. discriminate Test. }
     exists before,after,records. split;first exact Segment. split;first exact Run. split;first exact Link.
     split;last exact(conj WasNotIdle Idle).
     exact(NutProof.IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment_here choices initial whole after _ (NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial whole before after records Run Link Eval)).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma actual_guard_off choices initial whole current records:
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->~idle choices current ->
 is_zero(Store.acc 5597%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true.
Proof.
 move=>Run NonIdle.
 have[_ Guard]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices(LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current))[::]_ _ 5597%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)(462,27)5597%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 5591%num)(@Econst VarOrder.T(Fuint 3)(zeros 3)))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard.
 rewrite(CacheFakeProtocolFields.CacheFakeProtocolFields.field_type(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)5591%num(Fuint 3)ltac:(cbn[CacheFakeProtocolFields.CacheFakeProtocolFields.typed_fields List.In];tauto))in Guard.
 have Width:=CacheFakeActualStateWidth.CacheFakeActualStateWidth.actual_width choices initial whole current records Run.
 cbn[LoFirrtl.ebinop_op]in Guard. rewrite size_nseq /= !zext0 in Guard. cbn[LoFirrtl.binop_bcmp]in Guard. rewrite Width ?size_nseq /= !zext0 in Guard.
 case Equal:(Store.acc 5591%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))==zeros 3)in Guard.
 - exfalso. exact(NonIdle(elimT eqP Equal)).
 - by rewrite Guard.
Qed.
Lemma state_carry choices initial whole before after:
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 Store.acc 5591%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=Store.acc 5591%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))).
Proof.
 move=>Link. destruct Link as[k older i0 s0 i1 s1 tok stores captured labels credit query output v0 v1 Actual Prefix Trace].
 exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 5591%num 3 158%num NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_prefix NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_split NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_after CacheFakeProtocolInitialization.CacheFakeProtocolInitialization.state_pending_frame).
Qed.
Theorem actual_return_cause choices initial whole first current:
 NutProof.IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole first current ->~idle choices first ->idle choices current ->
 exists before after records,NutProof.IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole first before /\NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after /\
 NutProof.IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.segment choices initial whole after current /\idle choices after /\
 (is_zero(Store.acc 157%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false \/
 Store.acc 5591%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=from_nat 3 5).
Proof.
 move=>Segment NonIdle Idle.
 have[before[after[records[Prefix[Run[Link[Suffix[WasNotIdle NowIdle]]]]]]]]:=return_edge choices initial whole first current Segment NonIdle Idle.
 have Next:Store.acc 5591%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=zeros 3.
 { rewrite -(state_carry choices initial whole before after Link). exact NowIdle. }
 have Cause:=CacheFakeActualIdleInverse.CacheFakeActualIdleInverse.actual_nonidle_next_idle choices initial whole before records Run(actual_guard_off choices initial whole before records Run WasNotIdle)Next.
 exists before,after,records. exact(conj Prefix(conj Run(conj Link(conj Suffix(conj NowIdle Cause))))).
Qed.
Print Assumptions actual_return_cause.
End CacheFirstIdleReturnSegment.
