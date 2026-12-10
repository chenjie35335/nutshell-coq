From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require CacheFakeUserHistory FetchUserRelayHistory FetchUserSelection FetchPCResponse.
Module FetchRequestUserOrigin.
Theorem same_relay_history choices k states source:
 CacheFakeUserHistory.CacheFakeUserHistory.history choices k states source ->exists relay,FetchUserRelayHistory.FetchUserRelayHistory.history choices k states relay.
Proof. intro History. induction History as[inputs states Initialize|k previous inputs states source view History IH].
 - exists None. exact(FetchUserRelayHistory.FetchUserRelayHistory.initialized choices inputs states Initialize).
 - destruct IH as[relay HistoryR]. eexists. exact(FetchUserRelayHistory.FetchUserRelayHistory.step choices k previous inputs states relay view HistoryR).
Qed.
Definition ifu_event choices id store:Prop :=exists previous inputs states relay
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle id)previous inputs states),
 FetchUserRelayHistory.FetchUserRelayHistory.history choices id previous relay /\store=ActualRegisterLane.ActualRegisterLane.lane_store view.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids.
Theorem actual_request_user {choices k previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)source:
 CacheFakeUserHistory.CacheFakeUserHistory.history choices k previous source ->
 Store.acc 144%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=nseq 87 false \/
 exists id store,id<=k /\ifu_event choices id store /\Store.acc 144%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 87)(Store.acc 192%num store).
Proof. intro History. have[relay HistoryR]:=same_relay_history choices k previous source History.
 have[root[Root Next]]:=FetchUserRelayHistory.FetchUserRelayHistory.correspondence choices k previous relay HistoryR.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 5697%num 87 206%num FetchUserRelayBindings.FetchUserRelayBindings.data_decl_prefix FetchUserRelayBindings.FetchUserRelayBindings.data_decl_suffix root Root FetchUserRelayBindings.FetchUserRelayBindings.data_decl_split FetchUserRelayBindings.FetchUserRelayBindings.data_decl_after FetchUserRelayInitialization.FetchUserRelayInitialization.pending_frame.
 have Value:=FetchUserSelection.FetchUserSelection.actual_user view.
 case Select:(is_zero(Store.acc 5851%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value.
 - rewrite Carry Next FetchUserRelayHistory.FetchUserRelayHistory.fitted in Value.
   destruct relay as[[id store]|];last(left;exact Value).
   have[Earlier[older[oldinputs[oldstates[oldrelay[oldview[Past[Same Active]]]]]]]]:=FetchUserRelayHistory.FetchUserRelayHistory.origin_capture choices k previous _ HistoryR id store(erefl _).
   right. exists id,store. split;first exact(ltnW Earlier). split;last exact Value.
   exists older,oldinputs,oldstates,oldrelay,oldview. exact(conj Past Same).
 - right. exists k,(ActualRegisterLane.ActualRegisterLane.lane_store view). split;first exact(leqnn k). split;last exact Value.
   exists previous,inputs,states,relay,view. exact(conj HistoryR(erefl _)).
Qed.
Definition pc word:=extract 38 0(extract 81 0(LoCircuit.LoCircuit.fit(Fuint 87)word)).
Theorem actual_fifo_origin {choices k previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)source:
 CacheFakeUserHistory.CacheFakeUserHistory.history choices k previous source ->
 Store.acc 46394%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=nseq 39 false \/
 exists id store,id<k /\ifu_event choices id store /\Store.acc 46394%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=pc(Store.acc 192%num store).
Proof. intro History. have Value:=CacheFakeUserHistory.CacheFakeUserHistory.actual_fifo_pc view source History.
 destruct source as[[id store]|];last(left;exact Value).
 have[Earlier[older[oldinputs[oldstates[oldsource[oldview[Past[Same Active]]]]]]]]:=CacheFakeUserHistory.CacheFakeUserHistory.origin_capture choices k previous _ History id store(erefl _).
 subst store. have[Zero|[origin[originstore[Before[Event User]]]]]:=actual_request_user oldview oldsource Past.
 - left. cbn[CacheFakeUserHistory.CacheFakeUserHistory.value]in Value. rewrite Zero in Value. exact Value.
 - right. exists origin,originstore. split;first exact(leq_ltn_trans Before Earlier). split;first exact Event.
   cbn[CacheFakeUserHistory.CacheFakeUserHistory.value]in Value. rewrite User ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Value. exact Value.
Qed.
Print Assumptions same_relay_history.
Print Assumptions actual_request_user.
Print Assumptions actual_fifo_origin.
End FetchRequestUserOrigin.
