From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require FetchQueuePNPCJointHistory FetchQueuePNPCOwnerRead FetchRequestTagPNPC FetchRequestNextPC FetchIFUUser ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module FetchQueuePCPNPCRequestOwner.








Theorem actual_input_owner choices k previous inputs states cache relay q
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 FetchQueuePNPCJointHistory.FetchQueuePNPCJointHistory.joint choices k previous cache relay q ->
 is_zero(Store.acc 46570%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists slot entry,slot<4 /\q slot=Some entry /\FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.capture_id entry<k /\FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.witnessed choices entry /\
 Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 39)(FetchRequestUserOrigin.FetchRequestUserOrigin.pc(FetchRequestTagHistory.FetchRequestTagHistory.value(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.request_tag entry))) /\
 Store.acc 46564%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=FetchRequestNextPC.FetchRequestNextPC.next_pc(FetchRequestTagHistory.FetchRequestTagHistory.value(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.request_tag entry)) /\
 Store.acc 46568%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 46396%num(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.capture_store entry)).
Proof.
 move=>Joint Active.
 have[slot[entry[Bound[At[Earlier[Witness[PC[NPC Word]]]]]]]]:=FetchQueuePNPCOwnerRead.FetchQueuePNPCOwnerRead.actual_input_owner k cache relay q view Joint Active.
 have SourcePC:Store.acc 46394%num(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.capture_store entry)=FetchRequestUserOrigin.FetchRequestUserOrigin.pc(FetchRequestTagHistory.FetchRequestTagHistory.value(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.request_tag entry)).
 { destruct Witness as[old[oldinputs[oldstates[oldrelay[oldview[History[Same SourcePC]]]]]]]. exact SourcePC. }
 have SourceNPC:=FetchRequestTagPNPC.FetchRequestTagPNPC.same_entry_tag choices entry Witness.
 exists slot,entry. split;first exact Bound. split;first exact At. split;first exact Earlier. split;first exact Witness.
 split;first by rewrite PC SourcePC. split;last exact Word.
 rewrite NPC SourceNPC. unfold FetchRequestNextPC.FetchRequestNextPC.next_pc. by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(leqnn 39)).
Qed.
Print Assumptions actual_input_owner.
End FetchQueuePCPNPCRequestOwner.
