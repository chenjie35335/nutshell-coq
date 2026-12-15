From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRootInstances FastLoSegments NutCoreSegmentCertificates.
From NutProof Require DUTSupervisorCSRBindings ReferenceSupervisorCSRBindings DUTFrontendOpcodeBindings ReferenceMemoryZeroWriteValues MscratchWriteOwnerZero UIntNodeEquality GPRPhaseOriginalBindings GPRPhaseOriginalInitial.
Module SupervisorCSRAssertionObservation.








Definition number(k:NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.kind):nat:=match k with NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SEPC=>25|NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SCause=>27 end.
Definition dut(k:NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.kind):VarOrder.T:=match k with NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SEPC=>8493%num|NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SCause=>8497%num end.
Definition predicate(k:NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.kind):VarOrder.T:=match k with NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SEPC=>8666%num|NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SCause=>8670%num end.
Definition guard(k:NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.kind):VarOrder.T:=match k with NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SEPC=>8667%num|NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SCause=>8671%num end.
Definition enable(k:NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.kind):fexpr VarOrder.T:=match k with NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SEPC=>lo_assert_25_enable|NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SCause=>lo_assert_27_enable end.
Definition original(k:NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.kind)choices phase states:Prop:=match k with NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SEPC=>lo_assert_backend_wbu_checker_assert_72_25 choices phase states|NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.SCause=>lo_assert_backend_wbu_checker_assert_70_27 choices phase states end.
Definition positions:seq nat:=[::21367;21369;21430;21432;21876;21878;55586;55594;55841;55843;55930;55932;56259;56261;56698;56700].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_21367;lo_module_0_stmt_21369;lo_module_0_stmt_21430;lo_module_0_stmt_21432;lo_module_0_stmt_21876;lo_module_0_stmt_21878;lo_module_0_stmt_55586;lo_module_0_stmt_55594;lo_module_0_stmt_55841;lo_module_0_stmt_55843;lo_module_0_stmt_55930;lo_module_0_stmt_55932;lo_module_0_stmt_56259;lo_module_0_stmt_56261;lo_module_0_stmt_56698;lo_module_0_stmt_56700].
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filters:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Definition wires:seq(VarOrder.T*fgtyp):=[::(8493%num,Fuint 64);(8497%num,Fuint 64);(8963%num,Fuint 64);(8969%num,Fuint 64)].
Lemma initial_wires:all(fun f=>TE.vtyp f.1(firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)==f.2)wires=true.
Proof. vm_compute;reflexivity. Qed.
Lemma frame_wires:all(fun f=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1)lo_module_0_stmts)wires=true.
Proof. vm_compute;reflexivity. Qed.
Lemma canonical_predicates k:GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_field(predicate k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma canonical_guards k:GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_field(guard k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma original_shape k choices phase states:original k choices phase states=
 LoFormalVerification.LoFormalVerification.all_instances generated_lo_circuit 0%num(number k)choices phase(enable k)(@Eref VarOrder.T(predicate k))states.
Proof. destruct k;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma pending st:List.In st statements ->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold firrtl.LoCircuit.LoCircuit.pending;apply List.filter_In;split.
 - rewrite -slice in Member.
   apply(DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts positions).
   + move=>n In. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds In).
   + exact Member.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filters Member).
Qed.
Ltac member:=apply pending;cbn[statements List.In];tauto.
Lemma wire_type {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)wires ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>In. apply(NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct.
   move/eqP:(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_wires In)=>Found. exact Found.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ frame_wires In).
Qed.
Theorem delayed_observed_zero {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k:
 Store.acc(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.target k true)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->Store.acc(dut k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=>Current. have Zero:is_zero(Store.acc(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.target k true)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Current;exact(zeros_is_zero 64).
 have Out:is_zero(Store.acc(dut k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { destruct k;cbn[NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.target NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.reg dut N.succ]in Zero|-*.
 - have Z42010:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 42010%num 41874%num Zero(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42010%num(@Eref VarOrder.T 41874%num)ltac:(member)).
   have Z41639:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 41639%num 42010%num Z42010(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41639%num(@Eref VarOrder.T 42010%num)ltac:(member)).
   have Z8232:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8232%num 41639%num Z41639(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8232%num(@Eref VarOrder.T 41639%num)ltac:(member)).
   have Z7717:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 7717%num 8232%num Z8232(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7717%num(@Eref VarOrder.T 8232%num)ltac:(member)).
   have Z7718:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 7718%num 7717%num Z7717(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 7718%num(@Eref VarOrder.T 7717%num)ltac:(member)).
   have Z8492:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 8492%num 7718%num Z7718(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8492%num(@Eref VarOrder.T 7718%num)ltac:(member)).
   have Z8493:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8493%num 8492%num Z8492(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8493%num(@Eref VarOrder.T 8492%num)ltac:(member)).
   exact Z8493.
 - have Z42012:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 42012%num 41878%num Zero(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42012%num(@Eref VarOrder.T 41878%num)ltac:(member)).
   have Z41641:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 41641%num 42012%num Z42012(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41641%num(@Eref VarOrder.T 42012%num)ltac:(member)).
   have Z8234:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8234%num 41641%num Z41641(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8234%num(@Eref VarOrder.T 41641%num)ltac:(member)).
   have Z7721:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 7721%num 8234%num Z8234(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7721%num(@Eref VarOrder.T 8234%num)ltac:(member)).
   have Z7722:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 7722%num 7721%num Z7721(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 7722%num(@Eref VarOrder.T 7721%num)ltac:(member)).
   have Z8496:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 8496%num 7722%num Z7722(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8496%num(@Eref VarOrder.T 7722%num)ltac:(member)).
   have Z8497:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8497%num 8496%num Z8496(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8497%num(@Eref VarOrder.T 8496%num)ltac:(member)).
   exact Z8497.
 }
 have WireType:=wire_type view(dut k)(Fuint 64)ltac:(destruct k;cbn[dut wires List.In];tauto).
 have Shape:size(Store.acc(dut k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64.
 { destruct k;cbn[dut]in WireType|-*.
 - have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8493%num 8492%num 64 ltac:(member)WireType. by rewrite Alias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 - have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8497%num 8496%num 64 ltac:(member)WireType. by rewrite Alias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 }
 have Word:=is_zero_zeros Out. by rewrite Shape in Word.
Qed.
Theorem original_from_zero {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k:
 Store.acc(NutProof.DUTSupervisorCSRBindings.DUTSupervisorCSRBindings.target k true)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->Store.acc(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.output k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->original k choices phase states.
Proof.
 move=>DUT Ref. have DZero:=delayed_observed_zero view k DUT.
 have DT:=wire_type view(dut k)(Fuint 64)ltac:(destruct k;cbn[dut wires List.In];tauto).
 have RT:=wire_type view(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.output k)(Fuint 64)ltac:(destruct k;cbn[NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.output wires List.In];tauto).
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view(predicate k)(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T(dut k))(@Eref VarOrder.T(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.output k)))ltac:(apply pending;destruct k;cbn[predicate dut NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.output statements List.In];tauto).
 have Equal:Store.acc(dut k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.output k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)by rewrite DZero Ref.
 have Predicate:=UIntNodeEquality.UIntNodeEquality.equal_node choices phase[::]_ _(predicate k)(dut k)(NutProof.ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.output k)64 DT RT Equal Node.
 rewrite original_shape. apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts(number k)choices phase(enable k)(@Eref VarOrder.T(predicate k))states x0_top_lookup x0_instance_free)).
 rewrite(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view). move=>_. split.
 - exact(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_type _(canonical_predicates k)).
 - change(Some(Store.acc(predicate k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=Some[::true]). by rewrite Predicate.
Qed.
End SupervisorCSRAssertionObservation.
Print Assumptions SupervisorCSRAssertionObservation.original_from_zero.
