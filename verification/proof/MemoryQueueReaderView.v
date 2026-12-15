From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic OriginalALUAssertion ActualFlatEdgeView ActualRegisterLane LoInputKeys LoEvalInputs LoSettledMemorySnapshot MemoryQueueWriterBindings MemoryQueueReaderBindings MemoryQueueAcceptedWrite.
Module MemoryQueueReaderView.



Definition port (f:MemoryQueueWriterBindings.MemoryQueueWriterBindings.field) : freader_port VarOrder.T := match f with
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreWidth => @mk_freader_port VarOrder.T (9239%num) (9260%num) (9238%num) (9237%num)
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreData => @mk_freader_port VarOrder.T (9248%num) (9261%num) (9247%num) (9246%num)
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreAddress => @mk_freader_port VarOrder.T (9257%num) (9262%num) (9256%num) (9255%num)
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.LoadWidth => @mk_freader_port VarOrder.T (9322%num) (9343%num) (9321%num) (9320%num)
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.LoadAddress => @mk_freader_port VarOrder.T (9340%num) (9345%num) (9339%num) (9338%num)
 end.
Lemma single_reader f : reader (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f)=[::port f].
Proof. destruct f; reflexivity. Qed.
Lemma asynchronous f : read_latency (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f)=0.
Proof. destruct f; reflexivity. Qed.
Local Opaque lo_module_0_stmts.
Lemma memory_pending f : List.In (@Smem VarOrder.T (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f)) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - exact (MemoryQueueWriterBindings.MemoryQueueWriterBindings.actual_member f).
 - destruct f; reflexivity.
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.

Ltac reader_member := apply MemoryQueueReaderBindings.MemoryQueueReaderBindings.member_pending;
 cbn [MemoryQueueReaderBindings.MemoryQueueReaderBindings.statements List.In]; tauto.
Ltac reader_type := apply MemoryQueueReaderBindings.MemoryQueueReaderBindings.wire_type;
 cbn [MemoryQueueReaderBindings.MemoryQueueReaderBindings.wires List.In]; tauto.
Lemma reader_enabled {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 Store.acc (en (port f)) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true].
Proof.
 have Member : List.In (@Sfcnct VarOrder.T (en (port f)) (@Econst VarOrder.T (Fuint 1) [::true])) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { destruct f; reader_member. }
 have Typ : TE.vtyp (en (port f)) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { destruct f; reader_type. }
 have [word [Value Sink]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view _ _ Member.
 change (Some [::true]=Some word) in Value. inversion Value; subst word.
 by rewrite Typ in Sink.
Qed.
Definition deq_reg f : VarOrder.T := match f with
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.LoadWidth
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.LoadAddress => 9307%num
 | _ => 9224%num end.
Lemma reader_address {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 Store.acc (addr (port f)) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (deq_reg f) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 apply (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view).
 - destruct f; reader_member.
 - destruct f; reader_type.
Qed.

Theorem actual_reader_oldmemory choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false = Some states ->
 Store.acc (data (port f)) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.get_memory (mid (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f))
 (MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories previous)
 (Store.acc (addr (port f)) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Run.
 have Valid : firrtl.LoCircuit.LoCircuit.valid_sample lo_module_0_ports inputs = true.
 { eapply successful_eval_valid_sample; [exact nutcore_top_lookup|exact Run]. }
 have Disjoint := targets_disjoint_valid_sample _ _ _ _ nutcore_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known.
 have [executed History] := LoFormalNodeEquations.LoFormalNodeEquations.successful_settle_history _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_settle view).
 eapply LoSettledMemorySnapshot.LoSettledMemorySnapshot.history_async_single_reader.
 - exact History.
 - exact nut_pending_targets_nodup.
 - exact Disjoint.
 - exact (memory_pending f).
 - exact (single_reader f).
 - exact (asynchronous f).
 - exact (reader_enabled view f).
Qed.
Print Assumptions actual_reader_oldmemory.
End MemoryQueueReaderView.
