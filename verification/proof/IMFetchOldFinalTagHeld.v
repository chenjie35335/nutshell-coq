From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMFetchResponseRequestTagOrder IMFetchRequestDirect.
Module IMFetchOldFinalTagHeld.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module T:=FetchRequestTagHistory.FetchRequestTagHistory.
Module K:=IMFetchResponseRequestTagOrder.IMFetchResponseRequestTagOrder.
Theorem actual_held choices reset_sample initial whole first tag0 current tag:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->K.span choices initial whole first tag0 current tag ->
 forall id request,tag=Some(id,request) ->Nat.lt id(P.cycle choices first) ->tag0=Some(id,request).
Proof.
 move=>Init Domain Path. induction Path as[current tag|first tag0 before tag after records relay Path IH Run Link];move=>id request At Earlier.
 - exact At.
 - have Before:=K.cycle_order _ _ _ _ _ _ _ Path.
   have Direct:=IMFetchRequestDirect.IMFetchRequestDirect.actual_direct choices reset_sample initial whole Init Domain before records Run.
   unfold T.next_cache in At. case Capture:(is_zero(Store.acc 5630%num(A.lane_store(P.actual choices before))))in At.
   + exact(IH id request At Earlier).
   + unfold T.selected in At. rewrite Direct in At. inversion At;subst id request. exfalso. lia.
Qed.
Print Assumptions actual_held.
End IMFetchOldFinalTagHeld.
