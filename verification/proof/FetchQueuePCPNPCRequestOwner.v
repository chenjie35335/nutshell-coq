From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require FetchQueuePNPCJointHistory FetchQueuePNPCOwnerRead FetchRequestTagPNPC FetchRequestNextPC FetchIFUUser ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module FetchQueuePCPNPCRequestOwner.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module J:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.
Module T:=FetchRequestTagHistory.FetchRequestTagHistory.
Module N:=FetchRequestNextPC.FetchRequestNextPC.
Theorem actual_input_owner choices k previous inputs states cache relay q
 (view:V.edge_view choices(F.Cycle k)previous inputs states):
 FetchQueuePNPCJointHistory.FetchQueuePNPCJointHistory.joint choices k previous cache relay q ->
 is_zero(Store.acc 46570%num(A.lane_store view))=false ->
 exists slot entry,slot<4 /\q slot=Some entry /\J.capture_id entry<k /\J.witnessed choices entry /\
 Store.acc 46566%num(A.lane_store view)=C.fit(Fuint 39)(FetchRequestUserOrigin.FetchRequestUserOrigin.pc(T.value(J.request_tag entry))) /\
 Store.acc 46564%num(A.lane_store view)=N.next_pc(T.value(J.request_tag entry)) /\
 Store.acc 46568%num(A.lane_store view)=C.fit(Fuint 64)(Store.acc 46396%num(J.capture_store entry)).
Proof.
 move=>Joint Active.
 have[slot[entry[Bound[At[Earlier[Witness[PC[NPC Word]]]]]]]]:=FetchQueuePNPCOwnerRead.FetchQueuePNPCOwnerRead.actual_input_owner k cache relay q view Joint Active.
 have SourcePC:Store.acc 46394%num(J.capture_store entry)=FetchRequestUserOrigin.FetchRequestUserOrigin.pc(T.value(J.request_tag entry)).
 { destruct Witness as[old[oldinputs[oldstates[oldrelay[oldview[History[Same SourcePC]]]]]]]. exact SourcePC. }
 have SourceNPC:=FetchRequestTagPNPC.FetchRequestTagPNPC.same_entry_tag choices entry Witness.
 exists slot,entry. split;first exact Bound. split;first exact At. split;first exact Earlier. split;first exact Witness.
 split;first by rewrite PC SourcePC. split;last exact Word.
 rewrite NPC SourceNPC. unfold N.next_pc. by rewrite P.fit_uint_low(low_low _(leqnn 39)).
Qed.
Print Assumptions actual_input_owner.
End FetchQueuePCPNPCRequestOwner.
