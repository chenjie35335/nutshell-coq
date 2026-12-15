From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require CSRProofSupportMscratchInitialRelation CSRProofSupportMscratchOldStateTransport CSRProofSupportMscratchRegisterCommit ReferenceMscratchBranches MscratchRegisterBindings MscratchHistoryFrames ActualFlatEdgeView ActualRegisterLane NutCoreModel.
Module CSRProofSupportMscratchInitialFacts.
Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env.
Lemma invalid_zero_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 9772%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 9683%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 Store.acc 9683%num (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 64.
Proof.
 intros Invalid Zero. rewrite CSRProofSupportMscratchRegisterCommit.CSRProofSupportMscratchRegisterCommit.actual_reference_next.
 case Reset:(is_zero(Store.acc 8902%num (ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have InvalidBit:is_zero(Store.acc 9772%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Invalid.
 rewrite (ReferenceMscratchBranches.ReferenceMscratchBranches.invalid_holds view InvalidBit)
 CSRProofSupportMscratchOldStateTransport.CSRProofSupportMscratchOldStateTransport.actual_reference_old Zero. reflexivity.
Qed.
Lemma initial_current_zero choices initial_inputs initial k inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) initial inputs states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0] 0%num [::] [::] initial_inputs true=Some initial ->
 Store.acc 41899%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 /\
 Store.acc 9683%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 intro Initialize.
 have [root [Root [Dut Reference]]]:=CSRProofSupportMscratchInitialRelation.CSRProofSupportMscratchInitialRelation.initialized_next_registers_agree choices initial_inputs initial Initialize.
 have DutCarry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 41899%num 64 41545%num
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_prefix MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_suffix root Root
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_split MscratchRegisterBindings.MscratchRegisterBindings.mscratch_dut_decl_after MscratchHistoryFrames.MscratchHistoryFrames.dut_pending_frame.
 have ReferenceCarry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 9683%num 64 8903%num
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_prefix MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_suffix root Root
 MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_split MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_decl_after
 (MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame 9683%num MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_initial_known).
 split;[by rewrite DutCarry|by rewrite ReferenceCarry].
Qed.
Print Assumptions invalid_zero_next.
Print Assumptions initial_current_zero.
End CSRProofSupportMscratchInitialFacts.
