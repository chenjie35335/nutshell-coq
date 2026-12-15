From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require RFPhaseCorrespondence RFPhaseIndexedReadBridge RFOperandIndexedReadBridge IMNoExceptionStoreDataIndexedAssertionStep IMNoExceptionStoreAddressIndexedAssertionStep IMNoExceptionLoadAddressIndexedAssertionStep.
Module IMBankMemoryObservationStep.












Definition guarded_bank {choices}(point:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=
 is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point)))=true ->NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point)).
Lemma indexed_from_bank state index:NutProof.RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation state ->NutProof.RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation index state.
Proof.
 move=>Bank Positive Bound. have[PM RM]:=NutProof.RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.pair_members index Positive Bound.
 have Member:List.In index(iota 1 31).
 { apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in.
   rewrite mem_iota. apply/andP;split;[exact Positive|exact Bound]. }
 have[Physical[Reference Register]]:=proj1(List.Forall_forall _ _)NutProof.RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.paired_fields index Member.
 exact(Bank(NutProof.RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.dut_lane index)(NutProof.RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.reference_lane index)PM RM(Logic.eq_trans Physical(Logic.eq_sym Reference))).
Qed.
(* A joint-loop IH at this exact original-execution point, never an additional
   supported_run environment assumption. Old request operands are recovered by
   the already-proved same-owner selected-read/ledger bridges. *)
Theorem store_data79 choices inputs initial before after:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->guarded_bank before ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 (LoFormalVerification.LoFormalVerification.expr_true choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))[::](firrtl.LoFormalExpr.LoFormalExpr.PropertyEnable 79)lo_module_0_ports lo_module_0_stmts lo_assert_79_enable(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)) ->IMNoExceptionMemoryObservationBoundary.IMNoExceptionMemoryObservationBoundary.payload_compatible(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))) ->
 lo_assert_backend_wbu_checker_assert_18_79 choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after).
Proof.
 move=>Init Along Domain Bank Link Eval Payload.
 refine(IMNoExceptionStoreDataIndexedAssertionStep.IMNoExceptionStoreDataIndexedAssertionStep.actual_joint_step choices inputs initial before after Init Along Domain _ Link Eval Payload).
 move=>Enabled Clear. exact(indexed_from_bank _ _ (Bank Clear)).
Qed.
Theorem store_address80 choices inputs initial before after:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->guarded_bank before ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 (LoFormalVerification.LoFormalVerification.expr_true choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))[::](firrtl.LoFormalExpr.LoFormalExpr.PropertyEnable 80)lo_module_0_ports lo_module_0_stmts lo_assert_80_enable(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)) ->MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical(MemoryStoreAddressFourEventSupport.MemoryStoreAddressFourEventSupport.virtual_address(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))) ->
 lo_assert_backend_wbu_checker_assert_17_80 choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after).
Proof.
 move=>Init Along Domain Bank Link Eval Canonical.
 refine(IMNoExceptionStoreAddressIndexedAssertionStep.IMNoExceptionStoreAddressIndexedAssertionStep.actual_joint_step choices inputs initial before after Init Along Domain _ Link Eval Canonical).
 move=>Enabled Clear. exact(indexed_from_bank _ _ (Bank Clear)).
Qed.
Theorem load_address82 choices inputs initial before after:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->guarded_bank before ->
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 (LoFormalVerification.LoFormalVerification.expr_true choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))[::](firrtl.LoFormalExpr.LoFormalExpr.PropertyEnable 82)lo_module_0_ports lo_module_0_stmts lo_assert_82_enable(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)) ->MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical(MemoryOrdinaryLoadAddressEventSupport.MemoryOrdinaryLoadAddressEventSupport.virtual_address(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))) ->
 lo_assert_backend_wbu_checker_assert_15_82 choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after).
Proof.
 move=>Init Along Domain Bank Link Eval Canonical.
 refine(IMNoExceptionLoadAddressIndexedAssertionStep.IMNoExceptionLoadAddressIndexedAssertionStep.actual_joint_step choices inputs initial before after Init Along Domain _ Link Eval Canonical).
 move=>Enabled Clear. exact(indexed_from_bank _ _ (Bank Clear)).
Qed.
End IMBankMemoryObservationStep.
Print Assumptions IMBankMemoryObservationStep.store_data79.
Print Assumptions IMBankMemoryObservationStep.store_address80.
Print Assumptions IMBankMemoryObservationStep.load_address82.
