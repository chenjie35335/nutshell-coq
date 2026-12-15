From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require LoadDataQueueMemory LoadDataQueueValueEdge MemoryQueueHistory MemoryQueueInitial MemoryQueueFirstNoEnqueue MemoryQueueOrder.
Module LoadDataQueueContents.








Definition queue:=NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue.
Definition cell memories address:=firrtl.LoCircuit.LoCircuit.get_memory(mid NutProof.LoadDataQueueMemory.LoadDataQueueMemory.memory)memories[::address].
Definition payload(state:firrtl.LoCircuit.LoCircuit.module_state):=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 1791%num(firrtl.LoCircuit.LoCircuit.current_values state)).
Definition next_contents(state:firrtl.LoCircuit.LoCircuit.module_state):=
 NutProof.MemoryQueueOrder.MemoryQueueOrder.contents(lsb(Store.acc(NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg queue)(firrtl.LoCircuit.LoCircuit.next_registers state)))
 (lsb(Store.acc(NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg queue)(firrtl.LoCircuit.LoCircuit.next_registers state)))
 (lsb(Store.acc(NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.full_reg queue)(firrtl.LoCircuit.LoCircuit.next_registers state)))(cell(firrtl.LoCircuit.LoCircuit.next_memories state)).
Definition advance{X:Type}(ev:NutProof.MemoryQueueHistory.MemoryQueueHistory.event)(value:X)(words:seq X):=
 if NutProof.MemoryQueueHistory.MemoryQueueHistory.normal ev then(if NutProof.MemoryQueueHistory.MemoryQueueHistory.dequeue ev then behead words else words)++(if NutProof.MemoryQueueHistory.MemoryQueueHistory.enqueue ev then[::value]else[::])else[::].
Lemma map_advance{X Y:Type}(f:X->Y)ev value words:
 map f(advance ev value words)=advance ev(f value)(map f words).
Proof.
 unfold advance. case:(NutProof.MemoryQueueHistory.MemoryQueueHistory.normal ev);last reflexivity. rewrite map_cat.
 have Tail:map f(behead words)=behead(map f words)by case:words.
 case:(NutProof.MemoryQueueHistory.MemoryQueueHistory.dequeue ev);case:(NutProof.MemoryQueueHistory.MemoryQueueHistory.enqueue ev);by rewrite /= ?Tail ?cats0.
Qed.
Lemma advance_forall{X:Type}(P:X->Prop)ev value words:
 List.Forall P words ->P value ->List.Forall P(advance ev value words).
Proof.
 move=>Old New. unfold advance. case:(NutProof.MemoryQueueHistory.MemoryQueueHistory.normal ev);last constructor.
 apply List.Forall_app. split.
 - case:(NutProof.MemoryQueueHistory.MemoryQueueHistory.dequeue ev);last exact Old. destruct words;first constructor. inversion Old;assumption.
 - case:(NutProof.MemoryQueueHistory.MemoryQueueHistory.enqueue ev);last constructor. constructor;[exact New|constructor].
Qed.
Lemma empty_transfer{X Y:Type}e d f(left:bool->X)(right:bool->Y):
 NutProof.MemoryQueueOrder.MemoryQueueOrder.contents e d f left=[::] ->NutProof.MemoryQueueOrder.MemoryQueueOrder.contents e d f right=[::].
Proof. unfold NutProof.MemoryQueueOrder.MemoryQueueOrder.contents. case:(MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f);[move=>_;reflexivity|]. case:(MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f);discriminate. Qed.
Lemma head_from_contents{X:Type}e d f(mem:bool->X)value tail:
 NutProof.MemoryQueueOrder.MemoryQueueOrder.contents e d f mem=value::tail ->mem d=value.
Proof. unfold NutProof.MemoryQueueOrder.MemoryQueueOrder.contents. case:(MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f);first discriminate. case:(MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f);move=>Equal;injection Equal;auto. Qed.
Theorem cell_update choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)e E:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1[::lo_module_0]0%num[::]previous inputs false=Some states ->
 Store.acc 9309%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::e] ->Store.acc 9358%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::E] ->
 forall address,cell(firrtl.LoCircuit.LoCircuit.next_memories(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))address=
 NutProof.MemoryQueueOrder.MemoryQueueOrder.written e E(payload(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))(cell(MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories previous))address.
Proof.
 move=>Run Ptr Fire address.
 have Each:=LoadDataQueueValueEdge.LoadDataQueueValueEdge.actual_accepted_write choices phase previous inputs states view e E Run Ptr Fire[::address].
 unfold cell,NutProof.MemoryQueueOrder.MemoryQueueOrder.written,payload. destruct E,address,e;exact Each.
Qed.
Theorem successful_state_step choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices p1 1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 next_contents(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)=advance(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of queue(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))(payload(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))(next_contents(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
Proof.
 move=>Run.
 have[e[d[f[iv[ready Facts]]]]]:=NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.successful_control_edge queue choices p0 p1 older i0 s0 i1 s1 before after.
 cbn zeta in Facts. destruct Facts as[Ve[Vd[Vf[FE[FD[NE[ND[NF[GE[GD Count]]]]]]]]]].
 have Update:=cell_update choices p1 s0 i1 s1 after e(NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire e d f iv)Run Ve FE.
 unfold MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories in Update. rewrite(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)in Update.
 rewrite(NutProof.MemoryQueueHistory.MemoryQueueHistory.current_carry choices p0 p1 older i0 s0 i1 s1 before after(NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_lane queue))in Ve.
 rewrite(NutProof.MemoryQueueHistory.MemoryQueueHistory.current_carry choices p0 p1 older i0 s0 i1 s1 before after(NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.deq_lane queue))in Vd.
 rewrite(NutProof.MemoryQueueHistory.MemoryQueueHistory.current_carry choices p0 p1 older i0 s0 i1 s1 before after(NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.full_lane queue))in Vf.
 unfold next_contents,advance,NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of. cbn[NutProof.MemoryQueueHistory.MemoryQueueHistory.normal NutProof.MemoryQueueHistory.MemoryQueueHistory.enqueue NutProof.MemoryQueueHistory.MemoryQueueHistory.dequeue NutProof.MemoryQueueHistory.MemoryQueueHistory.payload].
 rewrite NE ND NF Ve Vd Vf FE FD.
 case Normal:(is_zero(Store.acc(NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.reset_wire queue)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)));last reflexivity.
 rewrite(NutProof.MemoryQueueOrder.MemoryQueueOrder.contents_ext _ _ _ _ _ Update).
 exact(NutProof.MemoryQueueOrder.MemoryQueueOrder.contents_step e d f(NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire e d f iv)(NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.deq_fire e d f ready)(payload(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))(cell(firrtl.LoCircuit.LoCircuit.next_memories(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)))GE GD).
Qed.
Theorem initialized_first_empty choices initial_inputs initial k inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states):
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 next_contents(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)=[::].
Proof.
 move=>Initialize Run.
 have[initial_state[Root Zero]]:=MemoryQueueInitial.MemoryQueueInitial.initial_controls choices initial_inputs initial Initialize.
 have First:=MemoryQueueInitial.MemoryQueueInitial.first_state_step queue choices(LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states view initial_state Root Zero Run.
 have Fire:=MemoryQueueFirstNoEnqueue.MemoryQueueFirstNoEnqueue.first_enqueue_false queue choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle k)inputs states view Initialize.
 have NoEnqueue:NutProof.MemoryQueueHistory.MemoryQueueHistory.enqueue(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of queue(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=false.
 { change(lsb(Store.acc 9358%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false). by rewrite Fire. }
 have Empty:NutProof.MemoryQueueHistory.MemoryQueueHistory.next_contents queue(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)=[::].
 { rewrite First /NutProof.MemoryQueueHistory.MemoryQueueHistory.advance NoEnqueue. case:(NutProof.MemoryQueueHistory.MemoryQueueHistory.normal(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of queue(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)));last reflexivity. case:(NutProof.MemoryQueueHistory.MemoryQueueHistory.dequeue(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of queue(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)));reflexivity. }
 unfold next_contents,NutProof.MemoryQueueHistory.MemoryQueueHistory.next_contents in Empty|-*.
 exact(empty_transfer _ _ _ _ _ Empty).
Qed.
End LoadDataQueueContents.
