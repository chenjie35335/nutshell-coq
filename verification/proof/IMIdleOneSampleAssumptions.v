From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require FetchQueueInitialization FetchQueueRegisterBindings FetchQueueFields FetchQueueOutputs DUTIBFControlFields DUTIBFInvalidInput IMIdleOneSampleExecution LoRunPrefixComposition LoRunPrefixSamples.
Module IMIdleOneSampleAssumptions.









Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Local Opaque firrtl.LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem first_frontend_input_invalid choices initial_sample initial phase sample states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial sample states):
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_sample true=Some initial ->
 Store.acc 46570%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Initialize.
 have[root_head[Root_head[_ Next_head]]]:=NutProof.FetchQueueInitialization.FetchQueueInitialization.head_initial_zero choices initial_sample initial Initialize.
 have Carry_head:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47263%num 2 46400%num NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_prefix NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_suffix root_head Root_head NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_split NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_after NutProof.FetchQueueInitialization.FetchQueueInitialization.head_pending_frame.
 have Word_head:Store.acc 47263%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 by rewrite Carry_head Next_head;reflexivity.
 have[root_tail[Root_tail[_ Next_tail]]]:=NutProof.FetchQueueInitialization.FetchQueueInitialization.tail_initial_zero choices initial_sample initial Initialize.
 have Carry_tail:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47261%num 2 46400%num NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_prefix NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_suffix root_tail Root_tail NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_split NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_after NutProof.FetchQueueInitialization.FetchQueueInitialization.tail_pending_frame.
 have Word_tail:Store.acc 47261%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 by rewrite Carry_tail Next_tail;reflexivity.
 have[root_full[Root_full[_ Next_full]]]:=NutProof.FetchQueueInitialization.FetchQueueInitialization.full_initial_zero choices initial_sample initial Initialize.
 have Carry_full:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47259%num 1 46400%num NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_prefix NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_suffix root_full Root_full NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_split NutProof.FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_after NutProof.FetchQueueInitialization.FetchQueueInitialization.full_pending_frame.
 have Word_full:Store.acc 47259%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 1 0 by rewrite Carry_full Next_full;reflexivity.
 have Frontier:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(FetchQueueOutputs.FetchQueueOutputs.frontier 0 0 false).
 { constructor;first(split;[apply NutProof.FetchQueueFields.FetchQueueFields.field_type;cbn[NutProof.FetchQueueFields.FetchQueueFields.typed_fields List.In];tauto|exact Word_head]).
   constructor;first(split;[apply NutProof.FetchQueueFields.FetchQueueFields.field_type;cbn[NutProof.FetchQueueFields.FetchQueueFields.typed_fields List.In];tauto|exact Word_tail]).
   constructor;first(split;[apply NutProof.FetchQueueFields.FetchQueueFields.field_type;cbn[NutProof.FetchQueueFields.FetchQueueFields.typed_fields List.In];tauto|exact Word_full]). constructor. }
 have[_ Empty]:=FetchQueueOutputs.FetchQueueOutputs.actual_control view 0 0 false 47773%num(Fuint 1)[::false](erefl true)(erefl true)Frontier ltac:(cbn[FetchQueueOutputs.FetchQueueOutputs.targets FetchQueueRingAlgebra.FetchQueueRingAlgebra.empty List.In];tauto).
 have Relay:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46569%num 47773%num 1 ltac:(apply(NutProof.FetchQueueFields.FetchQueueFields.connection_pending 14657);cbn[NutProof.FetchQueueFields.FetchQueueFields.connections List.In];tauto)ltac:(apply NutProof.FetchQueueFields.FetchQueueFields.field_type;cbn[NutProof.FetchQueueFields.FetchQueueFields.typed_fields List.In];tauto).
 have Input:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46570%num 46569%num 1 ltac:(apply(DUTIBFControlFields.DUTIBFControlFields.connection_pending 15596);cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 by rewrite Input Relay Empty.
Qed.
Theorem actual_run_and_assumptions:
 exists result,generated_lo_run NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.choices NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.inputs=Some result /\lo_assumptions_along NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.choices NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.inputs.
Proof.
 have[initial[final[result[Initialize[Evaluate[Run State]]]]]]:=NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.actual_run_success.
 exists result. split;first exact Run.
 unfold lo_assumptions_along.
 apply(LoRunPrefixComposition.LoRunPrefixComposition.assumptions_from_actual_prefixes NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.inputs(lo_all_assumptions NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.choices)initial).
 - exact x0_top_lookup.
 - exact NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.shape.
 - rewrite NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.prefix_samples. vm_compute;reflexivity.
 - by rewrite NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.prefix_samples.
 - move=>j Positive Bound. rewrite NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.input_count in Bound.
   have One:j= 1 by move/ltP:Positive=>Positive;move/leP:Bound=>Bound;lia.
   subst j. exists final. split.
   + rewrite NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.prefix_samples. cbn[take firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples]. rewrite Evaluate. reflexivity.
   + have[view _]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle 0)initial(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)final Evaluate.
     have Invalid:=first_frontend_input_invalid NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.choices(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)initial(firrtl.LoFormalExpr.LoFormalExpr.Cycle 0)(firrtl.LoCircuit.LoCircuit.zero_sample lo_module_0_ports)final view Initialize.
     have Holds:=DUTIBFInvalidInput.DUTIBFInvalidInput.original_invalid_input view Invalid.
     change(lo_assume_frontend_assume_100 NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.choices(firrtl.LoFormalCircuit.LoFormalCircuit.observation_phase(LoFormalVerification.LoFormalVerification.prefix_inputs 1 NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.inputs))final).
     have Count:firrtl.LoFormalCircuit.LoFormalCircuit.input_count(LoFormalVerification.LoFormalVerification.prefix_inputs 1 NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.inputs)= 1.
     { rewrite LoRunPrefixSamples.LoRunPrefixSamples.prefix_count NutProof.IMIdleOneSampleExecution.IMIdleOneSampleExecution.input_count. reflexivity. }
     unfold firrtl.LoFormalCircuit.LoFormalCircuit.observation_phase. rewrite Count. exact Holds.
Qed.
End IMIdleOneSampleAssumptions.
Print Assumptions IMIdleOneSampleAssumptions.actual_run_and_assumptions.
