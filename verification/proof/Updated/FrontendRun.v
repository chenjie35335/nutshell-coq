From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import UpdatedNutCoreModel LoRunPrefixSamples.
From NutUpdated Require Import ResetExecution.
From NutUpdated Require Import UpdatedStatic TLBExecution DUTFrontendPipelineHistory.
Module FrontendRun.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Import ActualFlatEdgeView.
Import DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Local Opaque lo_module_0_stmts.
Lemma replay choices initial initial_sample xs states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] initial_sample true = Some initial ->
 ProtocolRun.execute choices initial xs states ->
 xs = [::] \/ exists k older sample (v:edge_view choices (F.Cycle k) older sample states) entry,
 size xs = k.+1 /\ history choices k states entry.
Proof.
 move: states. induction xs as [|sample prefix IH] using List.rev_ind; move=> states Init Exec.
 - by left.
 - change (ProtocolRun.execute choices initial (prefix ++ [::sample]) states) in Exec. rewrite cats1 in Exec. have [prev [Before Eval]] := ProtocolRun.split_last choices initial prefix sample states Exec.
   have [Empty|[k [older [oldinput [oldview [entry [Len Trace]]]]]]] := IH prev Init Before.
   + subst prefix. have [v _] := successful_edge_view choices (F.Cycle 0) prev sample states Eval.
     have Same : prev=initial.
     { change (Some initial=Some prev) in Before. by inversion Before. }
     subst prev. right. exists 0,initial,sample,v,None. split; first reflexivity.
     apply (first choices initial_sample initial 0 sample states v); assumption.
   + rewrite Len in Eval.
     have [v _] := successful_edge_view choices (F.Cycle k.+1) prev sample states Eval.
     right. exists k.+1,prev,sample,v,(advance k (ActualRegisterLane.lane_store oldview) entry).
     split.
     * rewrite size_cat /= addn1 Len. reflexivity.
     * exact (next choices k older oldinput prev sample states entry oldview v Trace Eval).
Qed.
Print Assumptions replay.
Theorem generated_history choices inputs result :
 generated_lo_run choices inputs = Some result ->
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs = [::] \/
 exists k older sample (v:edge_view choices (F.Cycle k) older sample (C.final_state result)) entry,
 size (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) = k.+1 /\
 history choices k (C.final_state result) entry.
Proof.
 move=> Run.
 have [initial [Init Exec]] := LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples
   choices 0%num [::lo_module_0] lo_module_0_ports lo_module_0_stmts inputs result
   nutcore_top_lookup (ResetExecution.generated_run_original choices inputs result Run).
 exact (replay choices initial _ _ _ Init Exec).
Qed.
Print Assumptions generated_history.
End FrontendRun.
