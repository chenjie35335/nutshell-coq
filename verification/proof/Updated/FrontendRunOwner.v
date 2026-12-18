From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import UpdatedNutCoreModel LoRunPrefixSamples.
From NutUpdated Require Import TLBExecution FrontendRun DUTFrontendPipelineHistory
  DUTFrontendPipelineWitness FrontendPCOwnerHistory FrontendPNPCOwnerHistory.

Module FrontendRunOwner.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module H := DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module W := DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.

(* One owner identifies the instruction and both PC fields.  The history is
   derived from the actual generated execution, including stalls and flushes. *)
Theorem generated_owner choices inputs result :
 generated_lo_run choices inputs = Some result ->
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs = [::] \/
 exists k older sample
   (view:ActualFlatEdgeView.edge_view choices (F.Cycle k) older sample (C.final_state result)) entry,
 size (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) = k.+1 /\
 H.history choices k (C.final_state result) entry /\
 H.correspondence (C.current_values (ActualFlatEdgeView.view_state view)) entry /\
 forall id source, entry = Some (id,source) ->
 id < k /\ W.capture_event choices id source /\
 Store.acc 3387%num (ActualRegisterLane.lane_store view) =
   C.fit (Fuint 39) (Store.acc 86749%num source) /\
 Store.acc 3386%num (ActualRegisterLane.lane_store view) =
   C.fit (Fuint 39) (Store.acc 86748%num source).
Proof.
 move=> Run.
 have [Empty|[k [older [sample [view [entry [Length History]]]]]]] :=
   FrontendRun.FrontendRun.generated_history choices inputs result Run.
 - by left.
 - right. exists k,older,sample,view,entry.
   split; first exact Length. split; first exact History.
   split.
   + exact (H.history_correspondence choices k _ entry History _
       (ActualFlatEdgeView.view_root view)).
   + move=> id source At.
     have [Earlier [Capture PC]] :=
       FrontendPCOwnerHistory.FrontendPCOwnerHistory.same_entry_ibf_pc
         choices k (C.final_state result) entry older sample view id source History At.
     have [_ [_ PNPC]] :=
       FrontendPNPCOwnerHistory.FrontendPNPCOwnerHistory.same_entry_ibf_pc
         choices k (C.final_state result) entry older sample view id source History At.
     exact (conj Earlier (conj Capture (conj PC PNPC))).
Qed.
Print Assumptions generated_owner.
End FrontendRunOwner.
