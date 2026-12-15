From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FetchQueuePNPCJointHistory FetchRequestQueueJointHistory FetchRequestTagHistory DUTFrontendPipelineExecution ActualFlatEdgeView ActualRegisterLane LoExecuteSamplesInversion.
Module FetchRequestTagReachedPrefix.









Definition reached choices initial whole(tag:NutProof.FetchRequestTagHistory.FetchRequestTagHistory.source):Prop:=match tag with
 |None=>True|Some(id,store)=>NutProof.DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id store end.
Definition entries_reached choices initial whole(q:NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.queue):Prop:=forall p entry,q p=Some entry ->
 NutProof.DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole(NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.capture_id entry)(NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.capture_store entry) /\
 reached choices initial whole(NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.request_tag entry).
Definition joint choices initial whole k states cache relay q:Prop:=
 NutProof.FetchQueuePNPCJointHistory.FetchQueuePNPCJointHistory.joint choices k states cache relay q /\reached choices initial whole cache /\
 reached choices initial whole relay /\entries_reached choices initial whole q.
Lemma tags_advance choices initial whole k store cache relay:
 NutProof.DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole k store ->reached choices initial whole cache ->reached choices initial whole relay ->
 reached choices initial whole(NutProof.FetchRequestTagHistory.FetchRequestTagHistory.next_cache k store cache relay) /\reached choices initial whole(NutProof.FetchRequestTagHistory.FetchRequestTagHistory.next_relay k store relay).
Proof.
 move=>Current Cache Relay. unfold NutProof.FetchRequestTagHistory.FetchRequestTagHistory.next_cache,NutProof.FetchRequestTagHistory.FetchRequestTagHistory.next_relay,NutProof.FetchRequestTagHistory.FetchRequestTagHistory.selected.
 destruct(is_zero(Store.acc 5630%num store)),(is_zero(Store.acc 5860%num store)),(is_zero(Store.acc 5851%num store));split;assumption.
Qed.
Lemma entries_advance choices initial whole k store cache q reset head enq:
 NutProof.DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole k store ->reached choices initial whole cache ->entries_reached choices initial whole q ->
 entries_reached choices initial whole(NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.update q reset head enq(NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.Entry k store cache)).
Proof.
 move=>Current Cache Old p entry At. unfold NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.update in At. destruct reset;first discriminate At.
 case Fresh:(enq&&(p==head))in At.
 - inversion At;subst entry. exact(conj Current Cache).
 - exact(Old p entry At).
Qed.
Theorem actual_step choices initial whole k previous inputs states cache relay q
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 joint choices initial whole k previous cache relay q ->NutProof.DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 exists head enq reset,
 joint choices initial whole k.+1 states(NutProof.FetchRequestTagHistory.FetchRequestTagHistory.next_cache k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)cache relay)(NutProof.FetchRequestTagHistory.FetchRequestTagHistory.next_relay k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)relay)
 (NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.update q reset head enq(NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.Entry k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)cache)).
Proof.
 move=>[History[Cache[Relay Entries]]]Current.
 have[head[enq[reset[_[_[_[_ Next]]]]]]]:=NutProof.FetchQueuePNPCJointHistory.FetchQueuePNPCJointHistory.actual_step choices k previous inputs states cache relay q view History.
 have[NextCache NextRelay]:=tags_advance choices initial whole k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)cache relay Current Cache Relay.
 exists head,enq,reset. exact(conj Next(conj NextCache(conj NextRelay(entries_advance choices initial whole k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)cache q reset head enq Current Cache Entries)))).
Qed.
Lemma execute_tail choices initial whole remaining:forall prefix k previous cache relay q final,
 whole=prefix++remaining ->size prefix=k ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num prefix initial=Some previous ->
 joint choices initial whole k previous cache relay q ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices k[::lo_module_0]0%num remaining previous=Some final ->
 exists last cache relay q,joint choices initial whole last final cache relay q.
Proof.
 induction remaining as[|sample remaining IH];move=>prefix k previous cache relay q final Whole Length Prefix History Run.
 - cbn[firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples]in Run. inversion Run;subst final. by exists k,cache,relay,q.
 - have[next[Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
   have[view _]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
   have NewWhole:whole=(prefix++[::sample])++remaining by rewrite -catA.
   have NewLength:size(prefix++[::sample])=k.+1.
   { have AppLength:=@seq.size_cat _ prefix [::sample].
     rewrite Length /= ?addn1 in AppLength. exact AppLength. }
   have NewRun:firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(prefix++[::sample])initial=Some next.
   { rewrite firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples_append Prefix add0n Length. cbn[firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples]. rewrite Evaluate. reflexivity. }
   have Current:NutProof.DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
   { exists(prefix++[::sample]),remaining,next,(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
     exact(conj NewWhole(conj NewLength(conj NewRun(conj(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view)Logic.eq_refl)))). }
   have[head[enq[reset Next]]]:=actual_step choices initial whole k previous sample next cache relay q view History Current.
   exact(IH(prefix++[::sample])k.+1 next(NutProof.FetchRequestTagHistory.FetchRequestTagHistory.next_cache k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)cache relay)(NutProof.FetchRequestTagHistory.FetchRequestTagHistory.next_relay k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)relay)
     (NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.update q reset head enq(NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.Entry k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)cache))final NewWhole NewLength NewRun Next Tail).
Qed.
Theorem execute_joint choices initial_inputs initial samples final:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num samples initial=Some final ->
 exists last cache relay q,joint choices initial samples last final cache relay q.
Proof.
 move=>Initialize Run.
 have First:joint choices initial samples 0 initial None None NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.cleared.
 { split;first exact(NutProof.FetchQueuePNPCJointHistory.FetchQueuePNPCJointHistory.initialized choices initial_inputs initial Initialize).
   split;first exact I. split;first exact I. move=>p entry At. discriminate At. }
 exact(execute_tail choices initial samples samples[::]0 initial None None NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.cleared final Logic.eq_refl Logic.eq_refl Logic.eq_refl First Run).
Qed.
(* This is the stronger join required by a cursor/PC history at an older
   request: the source request is in THIS initialized whole prefix, not merely
   some other execution with the same choices and numeric cycle identifier. *)
Theorem entry_original_request choices initial whole k states cache relay q p entry id request:
 joint choices initial whole k states cache relay q ->q p=Some entry ->NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.request_tag entry=Some(id,request) ->
 NutProof.DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id request.
Proof. move=>[_[_[_ Entries]]]At Source. have[_ Reach]:=Entries p entry At. by rewrite Source in Reach. Qed.
Print Assumptions actual_step.
Print Assumptions execute_joint.
Print Assumptions entry_original_request.
End FetchRequestTagReachedPrefix.
