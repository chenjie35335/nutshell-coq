From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CacheFakeUserCapture CacheFakeUserInitialization CacheFakeUserBindings FetchUserRelayCapture FetchUserRelayInitialization FetchUserRelayBindings FetchUserSelection FetchPCResponse FetchIFUUser FetchRequestUserOrigin ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module FetchRequestTagHistory.





Definition source:=option(nat*Store.t).
Definition value(s:source):=match s with None=>nseq 87 false|Some(_,request)=>firrtl.LoCircuit.LoCircuit.fit(Fuint 87)(Store.acc 192%num request)end.
Definition selected k store relay:source:=if is_zero(Store.acc 5851%num store)then relay else Some(k,store).
Definition next_cache k store cache relay:source:=if is_zero(Store.acc 5630%num store)then cache else selected k store relay.
Definition next_relay k store relay:source:=if is_zero(Store.acc 5860%num store)then relay else Some(k,store).
(* One history updates BOTH actual request-tag registers on the same edge.
   A delayed cache user retains the original relay tag, rather than being
   relabeled with the later cache-capture cycle. *)
Inductive history choices:nat->firrtl.LoCircuit.LoCircuit.circuit_state->source->source->Prop:=
| initialized inputs states:
 LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->history choices 0 states None None
| step k previous inputs states cache relay
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 history choices k previous cache relay ->
 history choices k.+1 states(next_cache k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)cache relay)(next_relay k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)relay).
Lemma fitted s:firrtl.LoCircuit.LoCircuit.fit(Fuint 87)(value s)=value s.
Proof.
 destruct s as[[id request]|];cbn[value];first exact(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(size_nseq _ _).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids TE.vtyp.
Theorem correspondence choices k states cache relay:
 history choices k states cache relay ->
 exists root,firrtl.LoCircuit.LoCircuit.state_at[::]states=Some root /\
 Store.acc 5565%num(firrtl.LoCircuit.LoCircuit.next_registers root)=value cache /\
 Store.acc 5697%num(firrtl.LoCircuit.LoCircuit.next_registers root)=value relay.
Proof.
 move=>History. induction History as[inputs states Initialize|k previous inputs states cache relay view History IH].
 - have[root[Root[_ Cache]]]:=CacheFakeUserInitialization.CacheFakeUserInitialization.initial_zero choices inputs states Initialize.
   have[other[Other[_ Relay]]]:=FetchUserRelayInitialization.FetchUserRelayInitialization.initial_zero choices inputs states Initialize.
   rewrite Root in Other. inversion Other;subst other.
   exists root. exact(conj Root(conj Cache Relay)).
 - have[root[Root[Cache Relay]]]:=IH.
   have CarryC:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view 5565%num 87 158%num CacheFakeUserBindings.CacheFakeUserBindings.data_decl_prefix CacheFakeUserBindings.CacheFakeUserBindings.data_decl_suffix root Root CacheFakeUserBindings.CacheFakeUserBindings.data_decl_split CacheFakeUserBindings.CacheFakeUserBindings.data_decl_after CacheFakeUserInitialization.CacheFakeUserInitialization.pending_frame.
   have CarryR:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view 5697%num 87 206%num FetchUserRelayBindings.FetchUserRelayBindings.data_decl_prefix FetchUserRelayBindings.FetchUserRelayBindings.data_decl_suffix root Root FetchUserRelayBindings.FetchUserRelayBindings.data_decl_split FetchUserRelayBindings.FetchUserRelayBindings.data_decl_after FetchUserRelayInitialization.FetchUserRelayInitialization.pending_frame.
   exists(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view). split.
   + rewrite(CacheFakeUserCapture.CacheFakeUserCapture.actual_capture view).
     unfold next_cache. case CacheHold:(is_zero(Store.acc 5630%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
     * by rewrite CarryC Cache fitted.
     * rewrite(FetchUserSelection.FetchUserSelection.actual_user view)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
       unfold selected. case Direct:(is_zero(Store.acc 5851%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
       by rewrite CarryR Relay fitted.
   + rewrite(FetchUserRelayCapture.FetchUserRelayCapture.actual_capture view).
     unfold next_relay. case RelayHold:(is_zero(Store.acc 5860%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
     by rewrite CarryR Relay fitted.
Qed.
Theorem fifo_pc choices k previous inputs states cache relay
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 history choices k previous cache relay ->
 Store.acc 46394%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=FetchRequestUserOrigin.FetchRequestUserOrigin.pc(value cache).
Proof.
 move=>History. have[root[Root[Cache Relay]]]:=correspondence choices k previous cache relay History.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view 5565%num 87 158%num CacheFakeUserBindings.CacheFakeUserBindings.data_decl_prefix CacheFakeUserBindings.CacheFakeUserBindings.data_decl_suffix root Root CacheFakeUserBindings.CacheFakeUserBindings.data_decl_split CacheFakeUserBindings.CacheFakeUserBindings.data_decl_after CacheFakeUserInitialization.CacheFakeUserInitialization.pending_frame.
 rewrite(FetchPCResponse.FetchPCResponse.actual_pc view)Carry Cache fitted.
 by rewrite FetchIFUUser.FetchIFUUser.pc_low FetchIFUUser.FetchIFUUser.extract39 FetchIFUUser.FetchIFUUser.extract82 FetchIFUUser.FetchIFUUser.low39_82.
Qed.
(* This recovers the original request tag at FIFO input. Accepted-request
   control and ordered ring occupancy are intentionally not inferred merely
   from a payload source; they are the next joint-history obligations. *)
Theorem fifo_tag_pc choices k previous inputs states cache relay id request
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 history choices k previous cache relay ->cache=Some(id,request) ->
 Store.acc 46394%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=FetchRequestUserOrigin.FetchRequestUserOrigin.pc(Store.acc 192%num request).
Proof.
 move=>History At. rewrite(fifo_pc choices k previous inputs states cache relay view History)At.
 cbn[value]. rewrite !FetchIFUUser.FetchIFUUser.pc_low NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 exact(FetchIFUUser.FetchIFUUser.low39_87 _).
Qed.
Definition routing_event choices id request:Prop:=
 exists previous inputs states cache relay
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle id)previous inputs states),
 history choices id previous cache relay /\request=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view /\
 (is_zero(Store.acc 5860%num request)=false \/
  is_zero(Store.acc 5630%num request)=false /\is_zero(Store.acc 5851%num request)=false).
Definition tagged_before choices k(s:source):Prop:=forall id request,
 s=Some(id,request)->id<k /\routing_event choices id request.
Lemma tagged_later choices k s:tagged_before choices k s ->tagged_before choices k.+1 s.
Proof.
 move=>Before id request At. have[Earlier Event]:=Before id request At.
 exact(conj(ltn_trans Earlier(ltnSn k))Event).
Qed.
Theorem origin_events choices k states cache relay:
 history choices k states cache relay ->
 tagged_before choices k cache /\tagged_before choices k relay.
Proof.
 move=>History. induction History as[inputs states Initialize|k previous inputs states cache relay view History IH].
 - split;move=>id request At;discriminate At.
 - have[Cache Relay]:=IH.
   have Fresh:(is_zero(Store.acc 5860%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false \/
     is_zero(Store.acc 5630%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
     is_zero(Store.acc 5851%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false)->
     tagged_before choices k.+1(Some(k,NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { move=>Control id request At. inversion At;subst id request.
     split;first exact(ltnSn k).
     exists previous,inputs,states,cache,relay,view.
     exact(conj History(conj Logic.eq_refl Control)). }
   split.
   + unfold next_cache. case CacheHold:(is_zero(Store.acc 5630%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
     * exact(tagged_later choices k cache Cache).
     * unfold selected. case Direct:(is_zero(Store.acc 5851%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
       -- exact(tagged_later choices k relay Relay).
       -- apply Fresh. right. exact(conj CacheHold Direct).
   + unfold next_relay. case RelayHold:(is_zero(Store.acc 5860%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
     * exact(tagged_later choices k relay Relay).
     * apply Fresh. left. exact RelayHold.
Qed.
Print Assumptions correspondence.
Print Assumptions fifo_tag_pc.
Print Assumptions origin_events.
End FetchRequestTagHistory.
