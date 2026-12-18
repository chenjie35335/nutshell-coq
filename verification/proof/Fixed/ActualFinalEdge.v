From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.
From firrtl Require Import LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic ResetExecution TLBExecution.
Module ActualFinalEdge.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module P := LoRunPrefixSamples.LoRunPrefixSamples.
Import ActualFlatEdgeView.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem generated choices inputs result :
 generated_lo_run choices inputs = Some result -> 0 < R.input_count inputs ->
 exists initial prefix sample previous
 (view:edge_view choices (F.Cycle (size prefix)) previous sample (C.final_state result)),
 P.samples inputs = rcons prefix sample /\
 ProtocolRun.initial_run choices inputs initial /\
 ProtocolRun.execute choices initial prefix previous /\
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::]
 previous sample false = Some (C.final_state result).
Proof.
 move=> Run Positive.
 have Raw := ResetExecution.ResetExecution.generated_run_original choices inputs result Run.
 have [initial [Init Execute]] := P.successful_run_exact_samples choices 0%num [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts inputs result nutcore_top_lookup Raw.
 have Parts (xs:seq C.sample) : 0 < size xs -> exists prefix sample, xs = rcons prefix sample.
 { case: xs /lastP => [|prefix sample] Bound; first discriminate. by exists prefix,sample. }
 have [prefix [sample Eq]] := Parts (P.samples inputs)
 ltac:(unfold P.samples; rewrite size_map size_iota; exact Positive).
 rewrite Eq in Execute.
 have [previous [Before Eval]] := ProtocolRun.split_last choices initial prefix sample
 (C.final_state result) Execute.
 have [view _] := successful_edge_view _ _ _ _ _ Eval.
 exists initial,prefix,sample,previous,view.
 exact (conj Eq (conj Init (conj Before Eval))).
Qed.
Print Assumptions generated.
End ActualFinalEdge.
