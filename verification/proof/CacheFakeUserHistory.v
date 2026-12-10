From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require CacheFakeUserCapture CacheFakeUserInitialization FetchPCResponse LoExecuteSamplesInversion.
Module CacheFakeUserHistory.
Definition origin := option(nat*Store.t).
Definition value (source:origin) := match source with None=>nseq 87 false |Some(_,store)=>LoCircuit.LoCircuit.fit(Fuint 87)(Store.acc 144%num store)end.
Definition advance k (store:Store.t)(source:origin):origin := if is_zero(Store.acc 5630%num store)then source else Some(k,store).
Inductive history choices : nat ->LoCircuit.LoCircuit.circuit_state ->origin ->Prop :=
| initialized inputs states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->history choices 0 states None
| step k previous inputs states source
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 history choices k previous source ->history choices k.+1 states(advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)source).
Lemma fitted source:LoCircuit.LoCircuit.fit(Fuint 87)(value source)=value source.
Proof. destruct source as[[id store]|];cbn[value];first exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
 apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(size_nseq _ _). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids.
Theorem correspondence choices k states source :history choices k states source ->
 exists root,LoCircuit.LoCircuit.state_at[::]states=Some root /\Store.acc 5565%num(LoCircuit.LoCircuit.next_registers root)=value source.
Proof. intro History. induction History as[inputs states Initialize|k previous inputs states source view History IH].
 - have[root[Root[Current Next]]]:=CacheFakeUserInitialization.CacheFakeUserInitialization.initial_zero choices inputs states Initialize. exists root. exact(conj Root Next).
 - destruct IH as[root[Root Next]].
   have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 5565%num 87 158%num CacheFakeUserBindings.CacheFakeUserBindings.data_decl_prefix CacheFakeUserBindings.CacheFakeUserBindings.data_decl_suffix root Root CacheFakeUserBindings.CacheFakeUserBindings.data_decl_split CacheFakeUserBindings.CacheFakeUserBindings.data_decl_after CacheFakeUserInitialization.CacheFakeUserInitialization.pending_frame.
   exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   rewrite(CacheFakeUserCapture.CacheFakeUserCapture.actual_capture view). unfold advance.
   destruct(is_zero(Store.acc 5630%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
   rewrite Carry Next. exact(fitted source).
Qed.
Theorem execute_history choices samples k previous final source:
 history choices k previous source ->LoFormalCircuit.LoFormalCircuit.execute_samples choices k[::lo_module_0]0%num samples previous=Some final ->
 exists final_source,history choices(k+size samples)final final_source.
Proof. move:k previous final source. induction samples as[|sample samples IH];intros k previous final source History Run.
 - cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Run. inversion Run;subst. exists source. by rewrite addn0.
 - have[states[Evaluate Rest]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
   have[view _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
   have After:=step choices k previous sample states source view History.
   have[final_source Final]:=IH k.+1 states final _ After Rest.
   exists final_source. change(history choices(k+(size samples).+1)final final_source). by rewrite addnS -addSn.
Qed.
Definition capture_event choices id store :Prop :=exists previous inputs states source
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle id)previous inputs states),
 history choices id previous source /\store=ActualRegisterLane.ActualRegisterLane.lane_store view /\is_zero(Store.acc 5630%num store)=false.
Theorem origin_capture choices k states source :history choices k states source ->forall id store,source=Some(id,store)->id<k /\capture_event choices id store.
Proof. intro History. induction History as[inputs states Initialize|k previous inputs states source view History IH];intros id store At;first discriminate At.
 unfold advance in At. case Active:(is_zero(Store.acc 5630%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in At.
 - have[Earlier Event]:=IH id store At. split;last exact Event. exact(ltn_trans Earlier(ltnSn k)).
 - inversion At;subst id store. split;first exact(ltnSn k). exists previous,inputs,states,source,view. exact(conj History(conj(erefl _)Active)).
Qed.
Theorem actual_fifo_pc {choices k previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)source:
 history choices k previous source ->
 Store.acc 46394%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 38 0(extract 81 0(value source)).
Proof. intro History. have[root[Root Next]]:=correspondence choices k previous source History.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 5565%num 87 158%num CacheFakeUserBindings.CacheFakeUserBindings.data_decl_prefix CacheFakeUserBindings.CacheFakeUserBindings.data_decl_suffix root Root CacheFakeUserBindings.CacheFakeUserBindings.data_decl_split CacheFakeUserBindings.CacheFakeUserBindings.data_decl_after CacheFakeUserInitialization.CacheFakeUserInitialization.pending_frame.
 rewrite(FetchPCResponse.FetchPCResponse.actual_pc view)Carry Next fitted. reflexivity.
Qed.
Print Assumptions execute_history.
Print Assumptions origin_capture.
Print Assumptions actual_fifo_pc.
End CacheFakeUserHistory.
