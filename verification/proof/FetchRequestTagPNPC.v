From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require FetchPNPCResponse FetchRequestTagHistory FetchRequestNextPC FetchRequestQueueJointHistory CacheFakeUserBindings CacheFakeUserInitialization ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module FetchRequestTagPNPC.








Definition tag_npc word:=extract 77 39(extract 81 0(LoCircuit.LoCircuit.fit(Fuint 87)word)).
Lemma tag_next_pc word:tag_npc word=FetchRequestNextPC.FetchRequestNextPC.next_pc word.
Proof.
 unfold tag_npc,FetchRequestNextPC.FetchRequestNextPC.next_pc. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low/extract/high !size_low.
 do 87 (let bit:=fresh "bit" in destruct word as[|bit word];[reflexivity|]).
 reflexivity.
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem fifo_pnpc choices k previous inputs states cache relay
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 FetchRequestTagHistory.FetchRequestTagHistory.history choices k previous cache relay ->
 Store.acc 46392%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=FetchRequestNextPC.FetchRequestNextPC.next_pc(FetchRequestTagHistory.FetchRequestTagHistory.value cache).
Proof.
 move=>History. have[root[Root[Cache Relay]]]:=FetchRequestTagHistory.FetchRequestTagHistory.correspondence choices k previous cache relay History.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 5565%num 87 158%num CacheFakeUserBindings.CacheFakeUserBindings.data_decl_prefix CacheFakeUserBindings.CacheFakeUserBindings.data_decl_suffix root Root CacheFakeUserBindings.CacheFakeUserBindings.data_decl_split CacheFakeUserBindings.CacheFakeUserBindings.data_decl_after CacheFakeUserInitialization.CacheFakeUserInitialization.pending_frame.
 rewrite(FetchPNPCResponse.FetchPNPCResponse.actual_pnpc view)Carry Cache.
 exact(tag_next_pc(FetchRequestTagHistory.FetchRequestTagHistory.value cache)).
Qed.
Theorem same_entry_tag choices entry:FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.witnessed choices entry ->
 Store.acc 46392%num(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.capture_store entry)=FetchRequestNextPC.FetchRequestNextPC.next_pc(FetchRequestTagHistory.FetchRequestTagHistory.value(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.request_tag entry)).
Proof.
 move=>[previous[inputs[states[relay[view[History[Same PC]]]]]]].
 rewrite Same. exact(fifo_pnpc choices(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.capture_id entry)previous inputs states(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.request_tag entry)relay view History).
Qed.
Print Assumptions tag_next_pc.
Print Assumptions fifo_pnpc.
Print Assumptions same_entry_tag.
End FetchRequestTagPNPC.
