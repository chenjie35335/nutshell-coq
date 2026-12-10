From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require CSRProofSupportMscratchProfile.
Module CSRProofSupportMscratchProfileViews.
Theorem first_snapshot choices k states tokens origin events current_store :
 CSRProofSupportMscratchProfile.CSRProofSupportMscratchProfile.profiled_history choices k states tokens origin events None current_store ->
 exists initial_inputs initial samples
 (first:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) initial samples states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0] 0%num [::] [::] initial_inputs true=Some initial /\
 current_store=ActualRegisterLane.ActualRegisterLane.lane_store first.
Proof.
 intro Profile.
 inversion Profile as [ii initial firstcycle samples final first Initialize Evaluate|];subst.
 exists ii,initial,samples,first. split; first exact Initialize. reflexivity.
Qed.
Theorem previous_snapshot choices k states tokens origin events previous_store current_store :
 CSRProofSupportMscratchProfile.CSRProofSupportMscratchProfile.profiled_history choices k states tokens origin events (Some previous_store) current_store ->
 exists oldcycle older oldinputs oldstates middleinputs oldtokens oldorigin oldevents
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle oldcycle) older oldinputs oldstates)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle oldcycle.+1) oldstates middleinputs states),
 k=oldcycle.+1 /\
 MscratchJointEffectHistory.MscratchJointEffectHistory.history choices oldcycle oldstates oldtokens oldorigin oldevents /\
 previous_store=ActualRegisterLane.ActualRegisterLane.lane_store dut /\
 current_store=ActualRegisterLane.ActualRegisterLane.lane_store middle.
Proof.
 intro Profile.
 inversion Profile as [|oldcycle older i0 s0 i1 s1 oldtokens oldorigin oldevents previous_cache dut middle Past Support Evaluate];subst.
 exists oldcycle,older,i0,s0,i1,oldtokens,oldorigin,oldevents,dut,middle.
 split;first reflexivity. split.
 - exact (CSRProofSupportMscratchProfile.CSRProofSupportMscratchProfile.projects choices oldcycle s0 oldtokens oldorigin oldevents previous_cache (ActualRegisterLane.ActualRegisterLane.lane_store dut) Past).
 - by split.
Qed.
Print Assumptions first_snapshot.
Print Assumptions previous_snapshot.
End CSRProofSupportMscratchProfileViews.
