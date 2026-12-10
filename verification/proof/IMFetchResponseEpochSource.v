From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchSourcePrefixTag IMFetchOldFinalTagHeld FetchRequestTagPNPC.
Module IMFetchResponseEpochSource.
Module F:=IMFetchPhysicalTagFlow.IMFetchPhysicalTagFlow.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module E:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Module T:=FetchRequestTagHistory.FetchRequestTagHistory.
Module Tag:=IMFetchResponseRequestTagOrder.IMFetchResponseRequestTagOrder.
Theorem actual_epoch_source choices reset_sample initial whole current records cache relay q first old_id request response_id response:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->S.execution choices initial whole current records ->
 F.flow choices initial whole current cache relay q first ->cache=Some(old_id,request) ->
 E.reached choices initial whole response_id response ->Nat.lt old_id response_id ->Nat.le response_id(P.cycle choices current) ->
 exists point prior_records relay0 q0 seed,
 S.execution choices initial whole point prior_records /\P.cycle choices point=response_id /\A.lane_store(P.actual choices point)=response /\
 F.flow choices initial whole point(Some(old_id,request))relay0 q0 seed /\
 Tag.span choices initial whole point(Some(old_id,request))current cache /\
 Store.acc 46394%num response=FetchRequestUserOrigin.FetchRequestUserOrigin.pc(T.value(Some(old_id,request))) /\
 Store.acc 46392%num response=FetchRequestNextPC.FetchRequestNextPC.next_pc(T.value(Some(old_id,request))).
Proof.
 move=>Init Domain Run Flow At Reached Earlier Bound.
 have Source:=IMFetchSourcePrefixTag.IMFetchSourcePrefixTag.actual_source choices reset_sample initial whole current records cache relay q first response_id response Init Domain Run Flow Reached Bound.
 destruct Source as[point[prior_records[cache0[relay0[q0[seed[qend Facts]]]]]]].
 destruct Facts as[Past[Cycle[Store[Segment[Prefix[Trace[End Queue]]]]]]].
 have Age:Nat.lt old_id(P.cycle choices point)by rewrite Cycle.
 have Held:=IMFetchOldFinalTagHeld.IMFetchOldFinalTagHeld.actual_held choices reset_sample initial whole point cache0 current cache Init Domain Trace old_id request At Age.
 rewrite Held in Prefix,Trace.
 have[Joint _]:=F.facts _ _ _ _ _ _ _ _ Prefix.
 have History:=proj1(proj1(proj1(proj1(proj1 Joint)))).
 have PC:=T.fifo_pc choices(P.cycle choices point)(P.previous choices point)(P.inputs choices point)(P.states choices point)(Some(old_id,request))relay0(P.actual choices point)History.
 have NPC:=FetchRequestTagPNPC.FetchRequestTagPNPC.fifo_pnpc choices(P.cycle choices point)(P.previous choices point)(P.inputs choices point)(P.states choices point)(Some(old_id,request))relay0(P.actual choices point)History.
 rewrite Store in PC,NPC.
 exists point,prior_records,relay0,q0,seed. exact(conj Past(conj Cycle(conj Store(conj Prefix(conj Trace(conj PC NPC)))))).
Qed.
Print Assumptions actual_epoch_source.
End IMFetchResponseEpochSource.
