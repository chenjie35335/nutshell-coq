From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel.
From NutProof Require RFPhaseCorrespondence RFPhaseIndexedReadBridge RFOperandIndexedReadBridge IMNoExceptionStoreDataIndexedAssertionStep IMNoExceptionStoreAddressIndexedAssertionStep IMNoExceptionLoadAddressIndexedAssertionStep.
Module IMBankMemoryObservationStep.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Module I:=RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.
Module U:=RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Definition guarded_bank {choices}(point:P.point choices):Prop:=
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices point)))=true ->RF.state_relation(V.view_state(P.actual choices point)).
Lemma indexed_from_bank state index:RF.state_relation state ->U.indexed_relation index state.
Proof.
 move=>Bank Positive Bound. have[PM RM]:=I.pair_members index Positive Bound.
 have Member:List.In index(iota 1 31).
 { apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in.
   rewrite mem_iota. apply/andP;split;[exact Positive|exact Bound]. }
 have[Physical[Reference Register]]:=proj1(List.Forall_forall _ _)I.paired_fields index Member.
 exact(Bank(I.dut_lane index)(I.reference_lane index)PM RM(Logic.eq_trans Physical(Logic.eq_sym Reference))).
Qed.
(* A joint-loop IH at this exact original-execution point, never an additional
   supported_run environment assumption. Old request operands are recovered by
   the already-proved same-owner selected-read/ledger bridges. *)
Theorem store_data79 choices inputs initial before after:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->D.domain choices initial(Prefix.samples inputs) ->guarded_bank before ->
 P.link Q.StoreQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 (LoFormalVerification.LoFormalVerification.expr_true choices(F.Cycle(P.cycle choices after))[::](F.PropertyEnable 79)lo_module_0_ports lo_module_0_stmts lo_assert_79_enable(V.view_state(P.actual choices after)) ->IMNoExceptionMemoryObservationBoundary.IMNoExceptionMemoryObservationBoundary.payload_compatible(A.lane_store(P.actual choices after))) ->
 lo_assert_backend_wbu_checker_assert_18_79 choices(F.Cycle(P.cycle choices after))(P.states choices after).
Proof.
 move=>Init Along Domain Bank Link Eval Payload.
 refine(IMNoExceptionStoreDataIndexedAssertionStep.IMNoExceptionStoreDataIndexedAssertionStep.actual_joint_step choices inputs initial before after Init Along Domain _ Link Eval Payload).
 move=>Enabled Clear. exact(indexed_from_bank _ _ (Bank Clear)).
Qed.
Theorem store_address80 choices inputs initial before after:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->D.domain choices initial(Prefix.samples inputs) ->guarded_bank before ->
 P.link Q.StoreQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 (LoFormalVerification.LoFormalVerification.expr_true choices(F.Cycle(P.cycle choices after))[::](F.PropertyEnable 80)lo_module_0_ports lo_module_0_stmts lo_assert_80_enable(V.view_state(P.actual choices after)) ->MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical(MemoryStoreAddressFourEventSupport.MemoryStoreAddressFourEventSupport.virtual_address(A.lane_store(P.actual choices after)))) ->
 lo_assert_backend_wbu_checker_assert_17_80 choices(F.Cycle(P.cycle choices after))(P.states choices after).
Proof.
 move=>Init Along Domain Bank Link Eval Canonical.
 refine(IMNoExceptionStoreAddressIndexedAssertionStep.IMNoExceptionStoreAddressIndexedAssertionStep.actual_joint_step choices inputs initial before after Init Along Domain _ Link Eval Canonical).
 move=>Enabled Clear. exact(indexed_from_bank _ _ (Bank Clear)).
Qed.
Theorem load_address82 choices inputs initial before after:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(Prefix.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->D.domain choices initial(Prefix.samples inputs) ->guarded_bank before ->
 P.link Q.LoadQueue choices initial(Prefix.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 (LoFormalVerification.LoFormalVerification.expr_true choices(F.Cycle(P.cycle choices after))[::](F.PropertyEnable 82)lo_module_0_ports lo_module_0_stmts lo_assert_82_enable(V.view_state(P.actual choices after)) ->MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical(MemoryOrdinaryLoadAddressEventSupport.MemoryOrdinaryLoadAddressEventSupport.virtual_address(A.lane_store(P.actual choices after)))) ->
 lo_assert_backend_wbu_checker_assert_15_82 choices(F.Cycle(P.cycle choices after))(P.states choices after).
Proof.
 move=>Init Along Domain Bank Link Eval Canonical.
 refine(IMNoExceptionLoadAddressIndexedAssertionStep.IMNoExceptionLoadAddressIndexedAssertionStep.actual_joint_step choices inputs initial before after Init Along Domain _ Link Eval Canonical).
 move=>Enabled Clear. exact(indexed_from_bank _ _ (Bank Clear)).
Qed.
End IMBankMemoryObservationStep.
Print Assumptions IMBankMemoryObservationStep.store_data79.
Print Assumptions IMBankMemoryObservationStep.store_address80.
Print Assumptions IMBankMemoryObservationStep.load_address82.
