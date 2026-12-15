From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTMemoryReportWidthOwnerExecution LoExecuteLastEdge.
Module DUTMemoryReachedView.






Theorem reached_actual_view choices initial samples id source :
 NutProof.DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial samples id source ->
 exists sample rest suffix final phase previous input
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle phase) previous input final),
 samples=(sample::rest)++suffix /\
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::NutCoreModel.lo_module_0] (0%num) (sample::rest) initial=Some final /\
 source=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view.
Proof.
 move=> [prefix [suffix [final [state [Whole [Length [Run [Root Same]]]]]]]].
 destruct prefix as [|sample rest]; first discriminate Length.
 have [phase [previous [input Evaluate]]]:=LoExecuteLastEdge.LoExecuteLastEdge.nonempty_last_evaluation choices [::NutCoreModel.lo_module_0] (0%num) rest 0 sample initial final Run.
 have [view _]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
 have Equal:state=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { rewrite (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view) in Root. inversion Root; reflexivity. }
 subst state.
 exists sample,rest,suffix,final,phase,previous,input,view.
 exact (conj Whole (conj Run Same)).
Qed.
Print Assumptions reached_actual_view.
End DUTMemoryReachedView.
