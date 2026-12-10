From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require FetchPNPCResponse FetchRequestTagHistory FetchRequestNextPC FetchRequestQueueJointHistory CacheFakeUserBindings CacheFakeUserInitialization ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module FetchRequestTagPNPC.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module T:=FetchRequestTagHistory.FetchRequestTagHistory.
Module J:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Module N:=FetchRequestNextPC.FetchRequestNextPC.
Definition tag_npc word:=extract 77 39(extract 81 0(C.fit(Fuint 87)word)).
Lemma tag_next_pc word:tag_npc word=N.next_pc word.
Proof.
 unfold tag_npc,N.next_pc. rewrite P.fit_uint_low/extract/high !size_low.
 do 87 (let bit:=fresh "bit" in destruct word as[|bit word];[reflexivity|]).
 reflexivity.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Theorem fifo_pnpc choices k previous inputs states cache relay
 (view:V.edge_view choices(F.Cycle k)previous inputs states):
 T.history choices k previous cache relay ->
 Store.acc 46392%num(A.lane_store view)=N.next_pc(T.value cache).
Proof.
 move=>History. have[root[Root[Cache Relay]]]:=T.correspondence choices k previous cache relay History.
 have Carry:=A.lane_current_carry view 5565%num 87 158%num CacheFakeUserBindings.CacheFakeUserBindings.data_decl_prefix CacheFakeUserBindings.CacheFakeUserBindings.data_decl_suffix root Root CacheFakeUserBindings.CacheFakeUserBindings.data_decl_split CacheFakeUserBindings.CacheFakeUserBindings.data_decl_after CacheFakeUserInitialization.CacheFakeUserInitialization.pending_frame.
 rewrite(FetchPNPCResponse.FetchPNPCResponse.actual_pnpc view)Carry Cache.
 exact(tag_next_pc(T.value cache)).
Qed.
Theorem same_entry_tag choices entry:J.witnessed choices entry ->
 Store.acc 46392%num(J.capture_store entry)=N.next_pc(T.value(J.request_tag entry)).
Proof.
 move=>[previous[inputs[states[relay[view[History[Same PC]]]]]]].
 rewrite Same. exact(fifo_pnpc choices(J.capture_id entry)previous inputs states(J.request_tag entry)relay view History).
Qed.
Print Assumptions tag_next_pc.
Print Assumptions fifo_pnpc.
Print Assumptions same_entry_tag.
End FetchRequestTagPNPC.
