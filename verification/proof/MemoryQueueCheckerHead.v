From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView MemoryQueueReaderView
 MemoryQueueWriterBindings MemoryQueueOutputView MemoryQueueAcceptedWrite.
Module MemoryQueueCheckerHead.



Definition checker_wire f : VarOrder.T := match f with
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreWidth=>9120%num
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreData=>9124%num
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreAddress=>9128%num
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.LoadWidth=>9136%num
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.LoadAddress=>9140%num end.
Lemma checker_from_reader {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 Store.acc (checker_wire f) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit (data_type (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f))
 (Store.acc (data (MemoryQueueReaderView.MemoryQueueReaderView.port f))
 (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 destruct f.
 - exact (MemoryQueueOutputView.MemoryQueueOutputView.store_width_from_memory_reader view).
 - exact (MemoryQueueOutputView.MemoryQueueOutputView.store_data_from_memory_reader view).
 - exact (MemoryQueueOutputView.MemoryQueueOutputView.store_addr_from_memory_reader view).
 - exact (MemoryQueueOutputView.MemoryQueueOutputView.load_width_from_memory_reader view).
 - exact (MemoryQueueOutputView.MemoryQueueOutputView.load_addr_from_memory_reader view).
Qed.
(* Observation endpoint for original 78..82. This identifies the DUT side with
   the actual old queue cell; reference effect equality is not a premise or a
   conclusion here. *)
Theorem actual_checker_oldcell choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f d :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false=Some states ->
 Store.acc (MemoryQueueReaderView.MemoryQueueReaderView.deq_reg f)
 (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::d] ->
 Store.acc (checker_wire f) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit (data_type (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f))
 (MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.cell f
 (MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories previous) [::d]).
Proof.
 move=> Run Pointer.
 rewrite (checker_from_reader view f)
 (MemoryQueueReaderView.MemoryQueueReaderView.actual_reader_oldmemory choices phase previous inputs states view f Run)
 (MemoryQueueReaderView.MemoryQueueReaderView.reader_address view f) Pointer.
 destruct d; reflexivity.
Qed.
Print Assumptions actual_checker_oldcell.
End MemoryQueueCheckerHead.
