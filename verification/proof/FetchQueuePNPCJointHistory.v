From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FetchRequestQueueJointHistory FetchQueuePNPCLaneContracts FetchQueuePNPCSelectionBindings FetchQueueOriginState LoExecuteSamplesInversion ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module FetchQueuePNPCJointHistory.











Definition payloads values(q:NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.queue):Prop:=forall position entry,position<4 ->q position=Some entry ->
 Store.acc(NutProof.FetchQueuePNPCSelectionBindings.FetchQueuePNPCSelectionBindings.source 1 position)values=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 46392%num(NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.capture_store entry)).
Definition payload_state states q:Prop:=exists root,firrtl.LoCircuit.LoCircuit.state_at[::]states=Some root /\payloads(firrtl.LoCircuit.LoCircuit.next_registers root)q.
Definition joint choices k states cache relay q:Prop:=NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.joint choices k states cache relay q /\payload_state states q.
Theorem initialized choices inputs states:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 joint choices 0 states None None NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.cleared.
Proof.
 move=>Initialize. have Base:=NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.initialized choices inputs states Initialize.
 split;first exact Base. destruct Base as[History[Good Entries]].
 destruct Good as[root[head[tail[maybe[Root Rest]]]]].
 exists root. split;first exact Root. move=>position entry Bound At. discriminate At.
Qed.
Theorem actual_step choices k previous inputs states cache relay q
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 joint choices k previous cache relay q ->
 exists head enq reset,
 head<4 /\Store.acc 47263%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 head /\
 Store.acc 48096%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::enq] /\Store.acc 46399%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::reset] /\
 joint choices k.+1 states(NutProof.FetchRequestTagHistory.FetchRequestTagHistory.next_cache k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)cache relay)(NutProof.FetchRequestTagHistory.FetchRequestTagHistory.next_relay k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)relay)
 (NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.update q reset head enq(NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.Entry k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)cache)).
Proof.
 move=>[Old[root[Root Values]]].
 have[head[enq[reset[Bound[Head[Enq[Reset Next]]]]]]]:=NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.actual_step choices k previous inputs states cache relay q view Old.
 exists head,enq,reset. split;first exact Bound. split;first exact Head. split;first exact Enq. split;first exact Reset.
 split;first exact Next. exists(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 move=>position entry Position At.
 have Write:=NutProof.FetchQueuePNPCLaneContracts.FetchQueuePNPCLaneContracts.actual_write view 1 position head enq reset(erefl true)Position Bound Head Enq Reset.
 change(Store.acc(NutProof.FetchQueuePNPCSelectionBindings.FetchQueuePNPCSelectionBindings.source 1 position)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)
 (if reset then from_nat 39 0 else if enq&&(position==head)then Store.acc 46392%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc(NutProof.FetchQueuePNPCSelectionBindings.FetchQueuePNPCSelectionBindings.source 1 position)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Write.
 unfold NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.update in At. destruct reset;first discriminate At.
 case Fresh:(enq&&(position==head))in At.
 - inversion At;subst entry. rewrite Write Fresh. reflexivity.
 - rewrite Write Fresh(NutProof.FetchQueuePNPCLaneContracts.FetchQueuePNPCLaneContracts.actual_carry view 1 position root(erefl true)Position Root)(Values position entry Position At).
   exact(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent 39 _).
Qed.
Theorem current_payload choices k previous inputs states cache relay q
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)position entry:
 joint choices k previous cache relay q ->position<4 ->q position=Some entry ->
 Store.acc(NutProof.FetchQueuePNPCSelectionBindings.FetchQueuePNPCSelectionBindings.source 1 position)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 46392%num(NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.capture_store entry)).
Proof.
 move=>[_[root[Root Values]]]Bound At.
 by rewrite(NutProof.FetchQueuePNPCLaneContracts.FetchQueuePNPCLaneContracts.actual_carry view 1 position root(erefl true)Bound Root)(Values position entry Bound At).
Qed.
Lemma execute_tail choices samples:forall k initial cache relay q final,
 joint choices k initial cache relay q ->firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices k[::lo_module_0]0%num samples initial=Some final ->
 exists last cache relay q,joint choices last final cache relay q.
Proof.
 induction samples as[|sample samples IH];move=>k initial cache relay q final History Run.
 - cbn[firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples]in Run. inversion Run;subst final. by exists k,cache,relay,q.
 - have[next[Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
   have[view _]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
   have[head[enq[reset[_[_[_[_ New]]]]]]]:=actual_step choices k initial sample next cache relay q view History.
   exact(IH k.+1 next(NutProof.FetchRequestTagHistory.FetchRequestTagHistory.next_cache k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)cache relay)(NutProof.FetchRequestTagHistory.FetchRequestTagHistory.next_relay k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)relay)
   (NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.update q reset head enq(NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.Entry k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)cache))final New Tail).
Qed.
Theorem execute_joint choices initial_inputs initial samples final:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num samples initial=Some final ->
 exists last cache relay q,joint choices last final cache relay q.
Proof.
 move=>Initialize Run.
 exact(execute_tail choices samples 0 initial None None NutProof.FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.cleared final(initialized choices initial_inputs initial Initialize)Run).
Qed.
Print Assumptions actual_step.
Print Assumptions current_payload.
Print Assumptions execute_joint.
End FetchQueuePNPCJointHistory.
