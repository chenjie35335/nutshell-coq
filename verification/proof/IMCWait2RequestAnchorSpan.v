From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCFetchRequestNoPopAnchor IMCFetchNextInputSpan IBFWaitingTwoInputHold DUTIBFControlFields IBFIdleOddNoValid FetchRedirectCancellation.
Module IMCWait2RequestAnchorSpan.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp.
Lemma actual_no_pop choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=from_nat 2 2 ->
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=false ->
 is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true \/
 Store.acc 46318%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::false].
Proof.
 move=>State Clear. case Test:(is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))));first by left.
 have V:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)46570%num 46569%num 1 ltac:(eapply DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have Width:size(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))= 1 by rewrite V ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[bit Word]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ Width.
 rewrite Word in Test. destruct bit;last discriminate Test.
 have[_ Redirect]:=IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel_false _ Clear.
 have[_[_ Mask]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current).
 rewrite Redirect in Mask. right.
 exact(IBFWaitingTwoInputHold.IBFWaitingTwoInputHold.actual_no_input_ready(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)State Word Mask).
Qed.
(* This path is an internal actual history: each edge is in the same run,
   its current state is Wait2, and an actual reset/redirect ends the path.
   Input-valid and output-fire are unrestricted. In particular the final
   edge may consume the crossing CF while retaining the physical packet. *)
Inductive span choices initial whole:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->Prop:=
| same:forall current,span choices initial whole current current
| step:forall first before after records,
 span choices initial whole first before ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=from_nat 2 2 ->
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before))=false ->span choices initial whole first after.
Theorem preserve choices reset_sample initial whole first current anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->span choices initial whole first current ->
 forall cache relay q seed pending,IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole first cache relay q seed pending ->
 FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from anchor(IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices first q++IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources pending)(IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices first) ->
 exists cache1 relay1 q1 pending1,IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole current cache1 relay1 q1 seed pending1 /\
 FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from anchor(IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices current q1++IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources pending1)(IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices current).
Proof.
 move=>Init Domain Path. induction Path as[current|first before after records Path IH Run Link State Clear];move=>cache relay q seed pending Trace Chain.
 - exists cache,relay,q,pending. exact(conj Trace Chain).
 - have[c1[r1[q1[p1[Trace1 Chain1]]]]]:=IH cache relay q seed pending Trace Chain.
   exact(IMCFetchRequestNoPopAnchor.IMCFetchRequestNoPopAnchor.actual_step choices reset_sample initial whole before after records c1 r1 q1 seed p1 anchor Init Domain Run Trace1 Chain1 Link Clear(actual_no_pop choices before State Clear)).
Qed.
Theorem actual_input_pc choices reset_sample initial whole first current anchor cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->span choices initial whole first current ->
 IMCFetchActivePendingHistory.IMCFetchActivePendingHistory.history choices initial whole first cache relay q seed pending ->
 FetchRequestSourceChainMath.FetchRequestSourceChainMath.chain_from anchor(IMCFetchRequestSourceList.IMCFetchRequestSourceList.queued choices first q++IMCFetchRequestSourceList.IMCFetchRequestSourceList.pending_sources pending)(IMCFetchQuietPCSuccessor.IMCFetchQuietPCSuccessor.pc choices first) ->
 is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=anchor.
Proof.
 move=>Init Domain Path Trace Chain Active.
 have[c1[r1[q1[p1[Trace1 Chain1]]]]]:=preserve choices reset_sample initial whole first current anchor Init Domain Path cache relay q seed pending Trace Chain.
 exact(IMCFetchNextInputSpan.IMCFetchNextInputSpan.actual_input_pc choices reset_sample initial whole current c1 r1 q1 seed p1 anchor Init Domain Trace1 Chain1 Active).
Qed.
Print Assumptions actual_no_pop.
Print Assumptions preserve.
Print Assumptions actual_input_pc.
End IMCWait2RequestAnchorSpan.
