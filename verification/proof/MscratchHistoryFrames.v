From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic MscratchRegisterBindings.
Module MscratchHistoryFrames.
Strategy -100 [nut_pending nut_initial_known].
Local Opaque lo_module_0_stmts nut_pending nut_initial_known.
Lemma initial_known_pending_frame id : id \in nut_initial_known ->
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets id) nut_pending.
Proof.
 move=> Known. apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known id Member (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ Known)).
Qed.
Lemma dut_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (41899%num)) nut_pending.
Proof. exact (initial_known_pending_frame _ NutProof.MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_initial_known). Qed.
Lemma delay_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (41900%num)) nut_pending.
Proof. exact (initial_known_pending_frame _ NutProof.MscratchRegisterBindings.MscratchRegisterBindings.mscratch_delay_initial_known). Qed.
Print Assumptions dut_pending_frame.
Print Assumptions delay_pending_frame.
End MscratchHistoryFrames.
