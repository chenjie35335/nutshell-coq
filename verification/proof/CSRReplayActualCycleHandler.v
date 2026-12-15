From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalExpr.
From NutProof Require CSRReplaySequenceSuccess CSRReplayCycleSuccess CSRReplayMemoryMapWidths.
Module CSRReplayActualCycleHandler.
Theorem actual_cycle_handler choices : LoFormalExpr.LoFormalExpr.well_formed_choices choices -> CSRReplaySequenceSuccess.CSRReplaySequenceSuccess.cycle_handler choices.
Proof.
 intros Well phase previous sample Typed Good.
 destruct Typed as [prior [Prior [Registers Memories]]].
 move/andP:Good=>[Valid /eqP Keys].
 have [states [current [known [Run [Root [NextRegisters Edges]]]]]]:=CSRReplayCycleSuccess.CSRReplayCycleSuccess.actual_cycle_success choices phase previous prior sample Well Prior Registers Memories Valid Keys.
 have NextMemories:=CSRReplayMemoryMapWidths.CSRReplayMemoryMapWidths.actual_memory_widths known (LoCircuit.LoCircuit.current_values current) _ _ (LoCircuit.LoCircuit.next_memories current) (LoCircuit.LoCircuit.next_reads current) Memories Edges.
 exists states. split; first exact Run. exists current. exact (conj Root (conj NextRegisters NextMemories)).
Qed.
Print Assumptions actual_cycle_handler.
End CSRReplayActualCycleHandler.
