From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require FrontendPCOwnerHistory FrontendPNPCOwnerHistory DUTFrontendPipelineHistory DUTFrontendPipelineWitness ActualFlatEdgeView ActualRegisterLane.
Module FrontendCFPairOwner.




(* Both metadata fields are companions of ONE actual instruction entry.
   This is the predicted CF successor; it is not assumed resolved or equal
   to any architectural final PC. *)
Theorem same_entry_pair choices k states entry previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)id capture:
 NutProof.DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.history choices k states entry ->entry=Some(id,capture)->
 id<k /\DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id capture /\
 Store.acc 3387%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num capture) /\
 Store.acc 3386%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51298%num capture).
Proof.
 move=>History At.
 have[Earlier[Event PC]]:=FrontendPCOwnerHistory.FrontendPCOwnerHistory.same_entry_ibf_pc choices k states entry previous inputs view id capture History At.
 have[_[_ PNPC]]:=FrontendPNPCOwnerHistory.FrontendPNPCOwnerHistory.same_entry_ibf_pc choices k states entry previous inputs view id capture History At.
 exact(conj Earlier(conj Event(conj PC PNPC))).
Qed.
Print Assumptions same_entry_pair.
End FrontendCFPairOwner.
