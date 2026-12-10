From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require LoadDataQueueMemory LoadDataQueueValueEdge MemoryQueueHistory MemoryQueueInitial MemoryQueueFirstNoEnqueue MemoryQueueOrder.
Module LoadDataQueueContents.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module H:=MemoryQueueHistory.MemoryQueueHistory.
Module O:=MemoryQueueOrder.MemoryQueueOrder.
Module M:=LoadDataQueueMemory.LoadDataQueueMemory.
Definition queue:=Q.LoadQueue.
Definition cell memories address:=C.get_memory(mid M.memory)memories[::address].
Definition payload(state:C.module_state):=C.fit(Fuint 64)(Store.acc 1791%num(C.current_values state)).
Definition next_contents(state:C.module_state):=
 O.contents(lsb(Store.acc(Q.enq_reg queue)(C.next_registers state)))
 (lsb(Store.acc(Q.deq_reg queue)(C.next_registers state)))
 (lsb(Store.acc(Q.full_reg queue)(C.next_registers state)))(cell(C.next_memories state)).
Definition advance{X:Type}(ev:H.event)(value:X)(words:seq X):=
 if H.normal ev then(if H.dequeue ev then behead words else words)++(if H.enqueue ev then[::value]else[::])else[::].
Lemma map_advance{X Y:Type}(f:X->Y)ev value words:
 map f(advance ev value words)=advance ev(f value)(map f words).
Proof.
 unfold advance. case:(H.normal ev);last reflexivity. rewrite map_cat.
 have Tail:map f(behead words)=behead(map f words)by case:words.
 case:(H.dequeue ev);case:(H.enqueue ev);by rewrite /= ?Tail ?cats0.
Qed.
Lemma advance_forall{X:Type}(P:X->Prop)ev value words:
 List.Forall P words ->P value ->List.Forall P(advance ev value words).
Proof.
 move=>Old New. unfold advance. case:(H.normal ev);last constructor.
 apply List.Forall_app. split.
 - case:(H.dequeue ev);last exact Old. destruct words;first constructor. inversion Old;assumption.
 - case:(H.enqueue ev);last constructor. constructor;[exact New|constructor].
Qed.
Lemma empty_transfer{X Y:Type}e d f(left:bool->X)(right:bool->Y):
 O.contents e d f left=[::] ->O.contents e d f right=[::].
Proof. unfold O.contents. case:(MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f);[move=>_;reflexivity|]. case:(MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f);discriminate. Qed.
Lemma head_from_contents{X:Type}e d f(mem:bool->X)value tail:
 O.contents e d f mem=value::tail ->mem d=value.
Proof. unfold O.contents. case:(MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f);first discriminate. case:(MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f);move=>Equal;injection Equal;auto. Qed.
Theorem cell_update choices phase previous inputs states(view:V.edge_view choices phase previous inputs states)e E:
 R.eval_module choices phase 1[::lo_module_0]0%num[::]previous inputs false=Some states ->
 Store.acc 9309%num(A.lane_store view)=[::e] ->Store.acc 9358%num(A.lane_store view)=[::E] ->
 forall address,cell(C.next_memories(V.view_state view))address=
 O.written e E(payload(V.view_state view))(cell(MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories previous))address.
Proof.
 move=>Run Ptr Fire address.
 have Each:=LoadDataQueueValueEdge.LoadDataQueueValueEdge.actual_accepted_write choices phase previous inputs states view e E Run Ptr Fire[::address].
 unfold cell,O.written,payload. destruct E,address,e;exact Each.
Qed.
Theorem successful_state_step choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 R.eval_module choices p1 1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 next_contents(V.view_state after)=advance(H.event_of queue(V.view_state after))(payload(V.view_state after))(next_contents(V.view_state before)).
Proof.
 move=>Run.
 have[e[d[f[iv[ready Facts]]]]]:=Q.successful_control_edge queue choices p0 p1 older i0 s0 i1 s1 before after.
 cbn zeta in Facts. destruct Facts as[Ve[Vd[Vf[FE[FD[NE[ND[NF[GE[GD Count]]]]]]]]]].
 have Update:=cell_update choices p1 s0 i1 s1 after e(Q.enq_fire e d f iv)Run Ve FE.
 unfold MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories in Update. rewrite(V.view_root before)in Update.
 rewrite(H.current_carry choices p0 p1 older i0 s0 i1 s1 before after(Q.enq_lane queue))in Ve.
 rewrite(H.current_carry choices p0 p1 older i0 s0 i1 s1 before after(Q.deq_lane queue))in Vd.
 rewrite(H.current_carry choices p0 p1 older i0 s0 i1 s1 before after(Q.full_lane queue))in Vf.
 unfold next_contents,advance,H.event_of. cbn[H.normal H.enqueue H.dequeue H.payload].
 rewrite NE ND NF Ve Vd Vf FE FD.
 case Normal:(is_zero(Store.acc(Q.reset_wire queue)(A.lane_store after)));last reflexivity.
 rewrite(O.contents_ext _ _ _ _ _ Update).
 exact(O.contents_step e d f(Q.enq_fire e d f iv)(Q.deq_fire e d f ready)(payload(V.view_state after))(cell(C.next_memories(V.view_state before)))GE GD).
Qed.
Theorem initialized_first_empty choices initial_inputs initial k inputs states
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states):
 R.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 R.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 next_contents(V.view_state view)=[::].
Proof.
 move=>Initialize Run.
 have[initial_state[Root Zero]]:=MemoryQueueInitial.MemoryQueueInitial.initial_controls choices initial_inputs initial Initialize.
 have First:=MemoryQueueInitial.MemoryQueueInitial.first_state_step queue choices(LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states view initial_state Root Zero Run.
 have Fire:=MemoryQueueFirstNoEnqueue.MemoryQueueFirstNoEnqueue.first_enqueue_false queue choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle k)inputs states view Initialize.
 have NoEnqueue:H.enqueue(H.event_of queue(V.view_state view))=false.
 { change(lsb(Store.acc 9358%num(A.lane_store view))=false). by rewrite Fire. }
 have Empty:H.next_contents queue(V.view_state view)=[::].
 { rewrite First /H.advance NoEnqueue. case:(H.normal(H.event_of queue(V.view_state view)));last reflexivity. case:(H.dequeue(H.event_of queue(V.view_state view)));reflexivity. }
 unfold next_contents,H.next_contents in Empty|-*.
 exact(empty_transfer _ _ _ _ _ Empty).
Qed.
End LoadDataQueueContents.
