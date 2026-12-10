From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchRequestNoPopAnchor IMFetchNextInputSpan IBFWaitingTwoInputHold DUTIBFControlFields IBFIdleOddNoValid FetchRedirectCancellation.
Module IMWait2RequestAnchorSpan.
Module N:=IMFetchRequestNoPopAnchor.IMFetchRequestNoPopAnchor.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module C:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Module Q:=IMFetchQuietPCSuccessor.IMFetchQuietPCSuccessor.
Module B:=DUTIBFControlFields.DUTIBFControlFields.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Shape:=IBFIdleOddNoValid.IBFIdleOddNoValid.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp.
Lemma actual_no_pop choices(current:P.point choices):
 Store.acc 51294%num(A.lane_store(P.actual choices current))=from_nat 2 2 ->
 C.cancel(A.lane_store(P.actual choices current))=false ->
 is_zero(Store.acc 46570%num(A.lane_store(P.actual choices current)))=true \/
 Store.acc 46318%num(A.lane_store(P.actual choices current))=[::false].
Proof.
 move=>State Clear. case Test:(is_zero(Store.acc 46570%num(A.lane_store(P.actual choices current))));first by left.
 have V:=A.lane_reference_connection(P.actual choices current)46570%num 46569%num 1 ltac:(eapply B.connection_pending;cbn[B.connections List.In];tauto)ltac:(apply B.field_type;cbn[B.typed_fields List.In];tauto).
 have Width:size(Store.acc 46570%num(A.lane_store(P.actual choices current)))= 1 by rewrite V Fit.fit_uint_low size_low.
 have[bit Word]:=Shape.shape_one _ Width.
 rewrite Word in Test. destruct bit;last discriminate Test.
 have[_ Redirect]:=C.cancel_false _ Clear.
 have[_[_ Mask]]:=FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes(P.actual choices current).
 rewrite Redirect in Mask. right.
 exact(IBFWaitingTwoInputHold.IBFWaitingTwoInputHold.actual_no_input_ready(P.actual choices current)State Word Mask).
Qed.
(* This path is an internal actual history: each edge is in the same run,
   its current state is Wait2, and an actual reset/redirect ends the path.
   Input-valid and output-fire are unrestricted. In particular the final
   edge may consume the crossing CF while retaining the physical packet. *)
Inductive span choices initial whole:P.point choices->P.point choices->Prop:=
| same:forall current,span choices initial whole current current
| step:forall first before after records,
 span choices initial whole first before ->S.execution choices initial whole before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 Store.acc 51294%num(A.lane_store(P.actual choices before))=from_nat 2 2 ->
 C.cancel(A.lane_store(P.actual choices before))=false ->span choices initial whole first after.
Theorem preserve choices reset_sample initial whole first current anchor:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->span choices initial whole first current ->
 forall cache relay q seed pending,H.history choices initial whole first cache relay q seed pending ->
 M.chain_from anchor(L.queued choices first q++L.pending_sources pending)(Q.pc choices first) ->
 exists cache1 relay1 q1 pending1,H.history choices initial whole current cache1 relay1 q1 seed pending1 /\
 M.chain_from anchor(L.queued choices current q1++L.pending_sources pending1)(Q.pc choices current).
Proof.
 move=>Init Domain Path. induction Path as[current|first before after records Path IH Run Link State Clear];move=>cache relay q seed pending Trace Chain.
 - exists cache,relay,q,pending. exact(conj Trace Chain).
 - have[c1[r1[q1[p1[Trace1 Chain1]]]]]:=IH cache relay q seed pending Trace Chain.
   exact(N.actual_step choices reset_sample initial whole before after records c1 r1 q1 seed p1 anchor Init Domain Run Trace1 Chain1 Link Clear(actual_no_pop choices before State Clear)).
Qed.
Theorem actual_input_pc choices reset_sample initial whole first current anchor cache relay q seed pending:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->span choices initial whole first current ->
 H.history choices initial whole first cache relay q seed pending ->
 M.chain_from anchor(L.queued choices first q++L.pending_sources pending)(Q.pc choices first) ->
 is_zero(Store.acc 46570%num(A.lane_store(P.actual choices current)))=false ->
 Store.acc 46566%num(A.lane_store(P.actual choices current))=anchor.
Proof.
 move=>Init Domain Path Trace Chain Active.
 have[c1[r1[q1[p1[Trace1 Chain1]]]]]:=preserve choices reset_sample initial whole first current anchor Init Domain Path cache relay q seed pending Trace Chain.
 exact(IMFetchNextInputSpan.IMFetchNextInputSpan.actual_input_pc choices reset_sample initial whole current c1 r1 q1 seed p1 anchor Init Domain Trace1 Chain1 Active).
Qed.
Print Assumptions actual_no_pop.
Print Assumptions preserve.
Print Assumptions actual_input_pc.
End IMWait2RequestAnchorSpan.
