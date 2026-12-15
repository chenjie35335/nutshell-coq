From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FetchRequestTagHistory FetchQueueOriginState FetchQueueOriginStep FetchQueueOriginRead FrontendCaptureFetchQueueOwner IBFHalfwordPCContract ParameterizedRFTransitionCone FetchRequestUserOrigin FetchIFUUser ActualFlatEdgeView ActualRegisterLane LoExecuteSamplesInversion.
Module FetchRequestQueueJointHistory.







Record entry:=Entry {capture_id:nat;capture_store:Store.t;request_tag:NutProof.FetchRequestTagHistory.FetchRequestTagHistory.source}.
Definition queue:=nat->option entry.
Definition cleared:queue:=fun _=>None.
Definition erase(q:queue):NutProof.FetchQueueOriginState.FetchQueueOriginState.origins:=fun p=>match q p with None=>None|Some e=>Some(capture_store e)end.
Definition update(q:queue)reset head enq e:queue:=fun p=>if reset then None else if enq&&(p==head)then Some e else q p.
Definition witnessed choices e:Prop:=exists previous inputs states relay
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(capture_id e))previous inputs states),
 NutProof.FetchRequestTagHistory.FetchRequestTagHistory.history choices(capture_id e)previous(request_tag e)relay /\capture_store e=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view /\
 Store.acc 46394%num(capture_store e)=FetchRequestUserOrigin.FetchRequestUserOrigin.pc(NutProof.FetchRequestTagHistory.FetchRequestTagHistory.value(request_tag e)).
Definition joint choices k states cache relay q:Prop:=
 NutProof.FetchRequestTagHistory.FetchRequestTagHistory.history choices k states cache relay /\NutProof.FetchQueueOriginState.FetchQueueOriginState.good(fun _=>True)states(erase q) /\
 forall p e,q p=Some e->capture_id e<k /\witnessed choices e.
Lemma good_ext Predicate states a b:
 (forall p,a p=b p)->NutProof.FetchQueueOriginState.FetchQueueOriginState.good Predicate states a->NutProof.FetchQueueOriginState.FetchQueueOriginState.good Predicate states b.
Proof.
 move=>Equal[root[head[tail[maybe[Root[Head[Tail[Rep[Payload Occupied]]]]]]]]].
 exists root,head,tail,maybe. split;first exact Root. split;first exact Head. split;first exact Tail.
 split;first exact Rep. split.
 - move=>p Bound capture At. apply(Payload p Bound capture). by rewrite Equal.
 - move=>p Bound Active. have[capture At]:=Occupied p Bound Active.
   exists capture. by rewrite -Equal.
Qed.
Lemma erase_update q reset head enq e p:
 erase(update q reset head enq e)p=NutProof.FetchQueueOriginState.FetchQueueOriginState.update(erase q)reset head enq(capture_store e)p.
Proof. unfold erase,update,NutProof.FetchQueueOriginState.FetchQueueOriginState.update. destruct reset,(enq&&(p==head));reflexivity. Qed.
Theorem initialized choices inputs states:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 joint choices 0 states None None cleared.
Proof.
 move=>Initialize. split;first exact(NutProof.FetchRequestTagHistory.FetchRequestTagHistory.initialized choices inputs states Initialize).
 split;first exact(NutProof.FetchQueueOriginState.FetchQueueOriginState.initialized(fun _=>True)choices inputs states Initialize).
 move=>p e At. discriminate At.
Qed.
Theorem actual_step choices k previous inputs states cache relay q
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 joint choices k previous cache relay q ->
 exists head enq reset,
 head<4 /\Store.acc 47263%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 head /\
 Store.acc 48096%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::enq] /\Store.acc 46399%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::reset] /\
 joint choices k.+1 states(NutProof.FetchRequestTagHistory.FetchRequestTagHistory.next_cache k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)cache relay)(NutProof.FetchRequestTagHistory.FetchRequestTagHistory.next_relay k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)relay)
 (update q reset head enq(Entry k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)cache)).
Proof.
 move=>[History[Good Entries]].
 have[head[enq[reset[Bound[Head[Enq[Reset[Valid Next]]]]]]]]:=
 FetchQueueOriginStep.FetchQueueOriginStep.actual_step view(fun _=>True)(erase q)Good ltac:(intros;exact I).
 exists head,enq,reset. split;first exact Bound. split;first exact Head. split;first exact Enq. split;first exact Reset.
 split;first exact(NutProof.FetchRequestTagHistory.FetchRequestTagHistory.step choices k previous inputs states cache relay view History).
 split.
 - apply(good_ext(fun _=>True)states(NutProof.FetchQueueOriginState.FetchQueueOriginState.update(erase q)reset head enq(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
   (erase(update q reset head enq(Entry k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)cache))));last exact Next.
   move=>p. symmetry. exact(erase_update q reset head enq(Entry k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)cache)p).
 - move=>p e At. unfold update in At. destruct reset;first discriminate At.
   case Fresh:(enq&&(p==head))in At.
   + inversion At;subst e. split;first exact(ltnSn k).
     exists previous,inputs,states,relay,view. split;first exact History. split;first reflexivity.
     exact(NutProof.FetchRequestTagHistory.FetchRequestTagHistory.fifo_pc choices k previous inputs states cache relay view History).
   + have[Earlier Witness]:=Entries p e At.
     exact(conj(ltn_trans Earlier(ltnSn k))Witness).
Qed.
(* The actual fetch queue read now returns an entry with its original cache
   request tag, from the same initialized execution, paired with the same
   queue word and PC source. The caller supplies only the joint prefix IH. *)
Theorem output_request_owner choices k previous inputs states cache relay q
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 joint choices k previous cache relay q ->Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 exists slot e,slot<4 /\q slot=Some e /\capture_id e<k /\witnessed choices e /\
 Store.acc 46568%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 46396%num(capture_store e)) /\
 Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)
 (FetchRequestUserOrigin.FetchRequestUserOrigin.pc(NutProof.FetchRequestTagHistory.FetchRequestTagHistory.value(request_tag e))).
Proof.
 move=>[History[Good Entries]]Output.
 have[slot[capture[Bound[At[Allowed[Word PC]]]]]]:=
 FrontendCaptureFetchQueueOwner.FrontendCaptureFetchQueueOwner.output_queue_owner view(fun _=>True)(erase q)Good Output.
 unfold erase in At. destruct(q slot)as[e|]eqn:EntryAt;last discriminate At.
 inversion At;subst capture. have[Earlier Witness]:=Entries slot e EntryAt.
 have Source:Store.acc 46394%num(capture_store e)=FetchRequestUserOrigin.FetchRequestUserOrigin.pc(NutProof.FetchRequestTagHistory.FetchRequestTagHistory.value(request_tag e)).
 { destruct Witness as[old[oldinputs[oldstates[oldrelay[oldview[Old[Same ExactPC]]]]]]]. exact ExactPC. }
 exists slot,e. split;first exact Bound. split;first exact EntryAt. split;first exact Earlier.
 split;first exact Witness. split;first exact Word. by rewrite PC Source.
Qed.
Theorem entry_request_origin choices e:witnessed choices e ->
 (request_tag e=None /\Store.acc 46394%num(capture_store e)=nseq 39 false) \/
 exists id request,request_tag e=Some(id,request) /\id<capture_id e /\
 NutProof.FetchRequestTagHistory.FetchRequestTagHistory.routing_event choices id request /\
 Store.acc 46394%num(capture_store e)=low 39(Store.acc 51583%num request).
Proof.
 move=>[previous[inputs[states[relay[view[History[Same Source]]]]]]].
 destruct(request_tag e)as[[id request]|]eqn:Tag;rewrite ?Tag in History,Source.
 - right. have[Cache _]:=NutProof.FetchRequestTagHistory.FetchRequestTagHistory.origin_events choices(capture_id e)previous _ relay History.
   have[Earlier Event]:=Cache id request Logic.eq_refl.
   exists id,request. split;first reflexivity. split;first exact Earlier. split;first exact Event.
   rewrite Source. cbn[NutProof.FetchRequestTagHistory.FetchRequestTagHistory.value].
   rewrite !FetchIFUUser.FetchIFUUser.pc_low ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low FetchIFUUser.FetchIFUUser.low39_87.
   destruct Event as[old[oldinputs[oldstates[cache[oldrelay[oldview[Old[RequestSame Control]]]]]]]].
   have PC:=FetchIFUUser.FetchIFUUser.actual_user_pc oldview.
   rewrite -RequestSame FetchIFUUser.FetchIFUUser.pc_low in PC. exact PC.
 - left. split;first reflexivity. rewrite Source. reflexivity.
Qed.
Theorem normal_output_request_pc choices k previous inputs states cache relay q
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 joint choices k previous cache relay q ->Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 exists slot e,slot<4 /\q slot=Some e /\capture_id e<k /\witnessed choices e /\
 Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=FetchRequestUserOrigin.FetchRequestUserOrigin.pc(NutProof.FetchRequestTagHistory.FetchRequestTagHistory.value(request_tag e)).
Proof.
 move=>Joint Output Idle Mask.
 have[slot[e[Bound[At[Earlier[Witness[Word PC]]]]]]]:=output_request_owner choices k previous inputs states cache relay q view Joint Output.
 exists slot,e. split;first exact Bound. split;first exact At. split;first exact Earlier. split;first exact Witness.
 rewrite(IBFHalfwordPCContract.IBFHalfwordPCContract.normal_first_pc view Idle Mask)PC.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(Logic.eq_refl true:39<=39)).
 by rewrite FetchIFUUser.FetchIFUUser.pc_low(low_low _(Logic.eq_refl true:39<=39)).
Qed.
Theorem execute_joint choices samples k previous final cache relay q:
 joint choices k previous cache relay q ->firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices k[::lo_module_0]0%num samples previous=Some final ->
 exists final_cache final_relay final_queue,joint choices(k+size samples)final final_cache final_relay final_queue.
Proof.
 move:k previous final cache relay q. induction samples as[|sample samples IH];move=>k previous final cache relay q Joint Run.
 - cbn[firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples]in Run. inversion Run;subst final. exists cache,relay,q. by rewrite addn0.
 - have[states[Evaluate Rest]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
   have[view _]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
   have[head[enq[reset[_[_[_[_ After]]]]]]]:=actual_step choices k previous sample states cache relay q view Joint.
   have[final_cache[final_relay[final_queue Final]]]:=IH k.+1 states final _ _ _ After Rest.
   exists final_cache,final_relay,final_queue.
   change(joint choices(k+(size samples).+1)final final_cache final_relay final_queue).
   by rewrite addnS -addSn.
Qed.
Print Assumptions actual_step.
Print Assumptions output_request_owner.
Print Assumptions entry_request_origin.
Print Assumptions normal_output_request_pc.
Print Assumptions execute_joint.
End FetchRequestQueueJointHistory.
