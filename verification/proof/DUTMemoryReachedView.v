From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTMemoryReportWidthOwnerExecution LoExecuteLastEdge.
Module DUTMemoryReachedView.
Module E:=DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Theorem reached_actual_view choices initial samples id source :
 E.reached choices initial samples id source ->
 exists sample rest suffix final phase previous input
 (view:V.edge_view choices (F.Cycle phase) previous input final),
 samples=(sample::rest)++suffix /\
 R.execute_samples choices 0 [::NutCoreModel.lo_module_0] (0%num) (sample::rest) initial=Some final /\
 source=L.lane_store view.
Proof.
 move=> [prefix [suffix [final [state [Whole [Length [Run [Root Same]]]]]]]].
 destruct prefix as [|sample rest]; first discriminate Length.
 have [phase [previous [input Evaluate]]]:=LoExecuteLastEdge.LoExecuteLastEdge.nonempty_last_evaluation choices [::NutCoreModel.lo_module_0] (0%num) rest 0 sample initial final Run.
 have [view _]:=V.successful_edge_view _ _ _ _ _ Evaluate.
 have Equal:state=V.view_state view.
 { rewrite (V.view_root view) in Root. inversion Root; reflexivity. }
 subst state.
 exists sample,rest,suffix,final,phase,previous,input,view.
 exact (conj Whole (conj Run Same)).
Qed.
Print Assumptions reached_actual_view.
End DUTMemoryReachedView.
