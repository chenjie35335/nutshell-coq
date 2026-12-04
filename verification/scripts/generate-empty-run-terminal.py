#!/usr/bin/env python3
"""Prepare a final-checkpoint consumer; never run or recompute the model.

Run only after the complete 57590-action prefix and compact checkpoint exist.
Compilation checks the checkpoint todo and known-output metadata, then uses
proved composition. This generator itself establishes no execution witness.
"""
import argparse
from pathlib import Path
import re

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--checkpoint', required=True, help='e.g. NutCoreSegment016Compact')
p.add_argument('--state', required=True, help='e.g. nut_segment_compact_016')
p.add_argument('--prefix', default='nut_checked_prefix_57590')
p.add_argument('--output', type=Path, required=True)
a = p.parse_args()
for name in (a.checkpoint, a.state, a.prefix):
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', name):
        p.error('Coq names must be simple identifiers')
if a.output.exists():
    p.error('Refusing to overwrite an existing terminal proof')
a.output.write_text(f'''From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutProof Require Import NutCoreModel FastLoEvaluation FastLoSegments
 NutCoreExecutionWitness NutCoreSegmentSetup NutCoreSegmentCertificates
 NutCoreSegmentStart NutCoreSegmentChain NutCoreCheckedExecutionPrefix
 NutCoreStaticGuards NutCoreExecutionCompletion CheckpointTerminal.
From NutProof.checkpoints Require Import {a.checkpoint}.

Lemma nut_terminal_guard : nut_initial_guard = true.
Proof.
 unfold nut_initial_guard, nut_seg_inputs.
 rewrite nut_guard_ports_explicit nut_guard_supported.
 rewrite -!fast_uniq_correct nut_guard_declared_unique nut_guard_drivers_unique.
 rewrite nut_guard_zero_sample_valid. reflexivity.
Qed.

(* These are the only concrete endpoint checks. A nonterminal checkpoint or
   a missing output causes compilation failure, never a fallback witness. *)
Lemma nut_terminal_todo : idx_todo {a.state} = [::].
Proof. vm_compute. reflexivity. Qed.
Lemma nut_terminal_outputs : FC.all_known nut_final_outputs (idx_known {a.state}) = true.
Proof.
 unfold nut_final_outputs. rewrite nut_guard_output_ids_correct.
 vm_compute. reflexivity.
Qed.

Lemma nut_terminal_settlement : nut_segment_finish 57590 nut_seg_start =
 Some (idx_store {a.state}, idx_types {a.state}, idx_known {a.state}, idx_children {a.state}).
Proof.
 apply (indexed_terminal_prefix _ _ _ _ _ _ _ _ _ _ {a.state}).
 - exact {a.prefix}.
 - exact nut_terminal_todo.
Qed.
Theorem nut_complete_empty_run : exists result,
 FR.run_circuit nut_witness_choices generated_lo_circuit nut_empty_inputs = Some result.
Proof.
 exact (nut_empty_run_from_settlement _ _ _ _
   nut_terminal_guard nut_terminal_settlement nut_terminal_outputs).
Qed.
Print Assumptions nut_complete_empty_run.
''')
print(a.output)
