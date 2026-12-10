From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceBranchSelection BranchOwnerRFPhaseHold ReferenceRFEventReads PipelineResetCoherence ActualReferenceReset.
Module RFPhaseBranchLocalStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem selected_step choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner n:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 T.checker_token(T.advance_tokens k(L.lane_store before)tokens)=Some owner ->
 n<6 ->is_zero(Store.acc(ReferenceBranchSelection.ReferenceBranchSelection.guard n)(L.lane_store after))=false ->
 is_zero(Store.acc 1297%num(L.lane_store after))=true ->
 (is_zero(Store.acc 1297%num(L.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state before)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(V.view_state after).
Proof.
 move=>Evaluate Slot Bound Selected Reset Previous.
 have Pattern:=ReferenceBranchSelection.ReferenceBranchSelection.selected_pattern after n Bound Selected.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have[_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ before.
 have Clear:is_zero(Store.acc 1297%num(L.lane_store before))=true.
 { have Gate:=Slot. change((if is_zero(Store.acc 7922%num(L.lane_store before))then T.wb_token tokens else None)=Some owner)in Gate.
   rewrite CheckerReset in Gate. destruct(is_zero(Store.acc 1297%num(L.lane_store before)));first reflexivity. discriminate Gate. }
 have RefReset:is_zero(Store.acc 8902%num(L.lane_store after))=true by rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal after)Reset.
 exact(BranchOwnerRFPhaseHold.BranchOwnerRFPhaseHold.branch_owner_phase_hold choices k older i0 s0 i1 s1 tokens stores before after owner History Evaluate Slot RefReset Pattern(Previous Clear)).
Qed.
End RFPhaseBranchLocalStep.
