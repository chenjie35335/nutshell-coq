From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts LoRootInstances FastLoSegments NutCoreSegmentCertificates.
From NutProof Require DUTTValCSRBindings ReferenceTValCSRBindings DUTFrontendOpcodeBindings ReferenceMemoryZeroWriteValues MscratchWriteOwnerZero UIntNodeEquality GPRPhaseOriginalBindings GPRPhaseOriginalInitial ActualReferenceReset ActualReferenceResetBindings UIntForwardingFacts.
Module TValCSRAssertionObservation.








Definition number(k:NutProof.DUTTValCSRBindings.DUTTValCSRBindings.kind):nat:=match k with NutProof.DUTTValCSRBindings.DUTTValCSRBindings.STVal=>24|NutProof.DUTTValCSRBindings.DUTTValCSRBindings.MTVal=>31 end.
Definition dut(k:NutProof.DUTTValCSRBindings.DUTTValCSRBindings.kind):VarOrder.T:=match k with NutProof.DUTTValCSRBindings.DUTTValCSRBindings.STVal=>8491%num|NutProof.DUTTValCSRBindings.DUTTValCSRBindings.MTVal=>8503%num end.
Definition predicate(k:NutProof.DUTTValCSRBindings.DUTTValCSRBindings.kind):VarOrder.T:=match k with NutProof.DUTTValCSRBindings.DUTTValCSRBindings.STVal=>8664%num|NutProof.DUTTValCSRBindings.DUTTValCSRBindings.MTVal=>8678%num end.
Definition guard(k:NutProof.DUTTValCSRBindings.DUTTValCSRBindings.kind):VarOrder.T:=match k with NutProof.DUTTValCSRBindings.DUTTValCSRBindings.STVal=>8665%num|NutProof.DUTTValCSRBindings.DUTTValCSRBindings.MTVal=>8679%num end.
Definition cast_reset(k:NutProof.DUTTValCSRBindings.DUTTValCSRBindings.kind):VarOrder.T:=match k with NutProof.DUTTValCSRBindings.DUTTValCSRBindings.STVal=>8959%num|NutProof.DUTTValCSRBindings.DUTTValCSRBindings.MTVal=>8980%num end.
Definition enable(k:NutProof.DUTTValCSRBindings.DUTTValCSRBindings.kind):fexpr VarOrder.T:=match k with NutProof.DUTTValCSRBindings.DUTTValCSRBindings.STVal=>lo_assert_24_enable|NutProof.DUTTValCSRBindings.DUTTValCSRBindings.MTVal=>lo_assert_31_enable end.
Definition original(k:NutProof.DUTTValCSRBindings.DUTTValCSRBindings.kind)choices phase states:Prop:=match k with NutProof.DUTTValCSRBindings.DUTTValCSRBindings.STVal=>lo_assert_backend_wbu_checker_assert_73_24 choices phase states|NutProof.DUTTValCSRBindings.DUTTValCSRBindings.MTVal=>lo_assert_backend_wbu_checker_assert_66_31 choices phase states end.
Definition positions:seq nat:=[::21364;21370;21427;21433;21873;21879;55570;55571;55572;55598;55599;55600;55838;55844;55927;55933;56256;56262;56695;56701].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_21364;lo_module_0_stmt_21370;lo_module_0_stmt_21427;lo_module_0_stmt_21433;lo_module_0_stmt_21873;lo_module_0_stmt_21879;lo_module_0_stmt_55570;lo_module_0_stmt_55571;lo_module_0_stmt_55572;lo_module_0_stmt_55598;lo_module_0_stmt_55599;lo_module_0_stmt_55600;lo_module_0_stmt_55838;lo_module_0_stmt_55844;lo_module_0_stmt_55927;lo_module_0_stmt_55933;lo_module_0_stmt_56256;lo_module_0_stmt_56262;lo_module_0_stmt_56695;lo_module_0_stmt_56701].
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filters:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Definition wires:seq(VarOrder.T*fgtyp):=[::(8491%num,Fuint 64);(8503%num,Fuint 64);(8960%num,Fuint 64);(8981%num,Fuint 64)].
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
 Store.acc(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.target k true)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->Store.acc(dut k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=>Current. have Zero:is_zero(Store.acc(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.target k true)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Current;exact(zeros_is_zero 64).
 have Out:is_zero(Store.acc(dut k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { destruct k;cbn[NutProof.DUTTValCSRBindings.DUTTValCSRBindings.target NutProof.DUTTValCSRBindings.DUTTValCSRBindings.reg dut N.succ]in Zero|-*.
 - have Z42009:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 42009%num 41872%num Zero(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42009%num(@Eref VarOrder.T 41872%num)ltac:(member)).
   have Z41638:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 41638%num 42009%num Z42009(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41638%num(@Eref VarOrder.T 42009%num)ltac:(member)).
   have Z8231:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8231%num 41638%num Z41638(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8231%num(@Eref VarOrder.T 41638%num)ltac:(member)).
   have Z7715:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 7715%num 8231%num Z8231(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7715%num(@Eref VarOrder.T 8231%num)ltac:(member)).
   have Z7716:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 7716%num 7715%num Z7715(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 7716%num(@Eref VarOrder.T 7715%num)ltac:(member)).
   have Z8490:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 8490%num 7716%num Z7716(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8490%num(@Eref VarOrder.T 7716%num)ltac:(member)).
   have Z8491:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8491%num 8490%num Z8490(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8491%num(@Eref VarOrder.T 8490%num)ltac:(member)).
   exact Z8491.
 - have Z42015:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 42015%num 41882%num Zero(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42015%num(@Eref VarOrder.T 41882%num)ltac:(member)).
   have Z41644:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 41644%num 42015%num Z42015(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41644%num(@Eref VarOrder.T 42015%num)ltac:(member)).
   have Z8237:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8237%num 41644%num Z41644(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8237%num(@Eref VarOrder.T 41644%num)ltac:(member)).
   have Z7727:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 7727%num 8237%num Z8237(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7727%num(@Eref VarOrder.T 8237%num)ltac:(member)).
   have Z7728:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 7728%num 7727%num Z7727(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 7728%num(@Eref VarOrder.T 7727%num)ltac:(member)).
   have Z8502:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 8502%num 7728%num Z7728(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8502%num(@Eref VarOrder.T 7728%num)ltac:(member)).
   have Z8503:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8503%num 8502%num Z8502(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8503%num(@Eref VarOrder.T 8502%num)ltac:(member)).
   exact Z8503.
 }
 have WireType:=wire_type view(dut k)(Fuint 64)ltac:(destruct k;cbn[dut wires List.In];tauto).
 have Shape:size(Store.acc(dut k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64.
 { destruct k;cbn[dut]in WireType|-*.
 - have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8491%num 8490%num 64 ltac:(member)WireType. by rewrite Alias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 - have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8503%num 8502%num 64 ltac:(member)WireType. by rewrite Alias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 }
 have Word:=is_zero_zeros Out. by rewrite Shape in Word.
Qed.
Theorem original_from_zero {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k:
 Store.acc(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.target k true)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->Store.acc(NutProof.ReferenceTValCSRBindings.ReferenceTValCSRBindings.output k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->original k choices phase states.
Proof.
 move=>DUT Ref. have DZero:=delayed_observed_zero view k DUT.
 have DT:=wire_type view(dut k)(Fuint 64)ltac:(destruct k;cbn[dut wires List.In];tauto).
 have RT:=wire_type view(NutProof.ReferenceTValCSRBindings.ReferenceTValCSRBindings.output k)(Fuint 64)ltac:(destruct k;cbn[NutProof.ReferenceTValCSRBindings.ReferenceTValCSRBindings.output wires List.In];tauto).
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view(predicate k)(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T(dut k))(@Eref VarOrder.T(NutProof.ReferenceTValCSRBindings.ReferenceTValCSRBindings.output k)))ltac:(apply pending;destruct k;cbn[predicate dut NutProof.ReferenceTValCSRBindings.ReferenceTValCSRBindings.output statements List.In];tauto).
 have Equal:Store.acc(dut k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc(NutProof.ReferenceTValCSRBindings.ReferenceTValCSRBindings.output k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)by rewrite DZero Ref.
 have Predicate:=UIntNodeEquality.UIntNodeEquality.equal_node choices phase[::]_ _(predicate k)(dut k)(NutProof.ReferenceTValCSRBindings.ReferenceTValCSRBindings.output k)64 DT RT Equal Node.
 rewrite original_shape. apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts(number k)choices phase(enable k)(@Eref VarOrder.T(predicate k))states x0_top_lookup x0_instance_free)).
 rewrite(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view). move=>_. split.
 - exact(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_type _(canonical_predicates k)).
 - change(Some(Store.acc(predicate k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=Some[::true]). by rewrite Predicate.
Qed.
Lemma enable_shape k:enable k=
 @Eprim_binop VarOrder.T Band(@Eprim_binop VarOrder.T Band(@Eprim_binop VarOrder.T Band(@Econst VarOrder.T(Fuint 1)[::true])(@Eref VarOrder.T 8603%num))(@Eref VarOrder.T(guard k)))(@Econst VarOrder.T(Fuint 1)[::true]).
Proof. destruct k;reflexivity. Qed.
Lemma guard_off choices phase state k:
 Store.acc(guard k)(firrtl.LoCircuit.LoCircuit.current_values state)=[::false] ->
 ~LoFormalVerification.LoFormalVerification.expr_true choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.PropertyEnable(number k))lo_module_0_ports lo_module_0_stmts(enable k)state.
Proof.
 move=>Zero[_ Value].
 change(firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.PropertyEnable(number k))(enable k)(firrtl.LoCircuit.LoCircuit.current_values state)X0TypeEnvironment.X0TypeEnvironment.canonical_types=Some[::true])in Value.
 rewrite(firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value(enable k)choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.PropertyEnable(number k))(firrtl.LoCircuit.LoCircuit.current_values state)X0TypeEnvironment.X0TypeEnvironment.canonical_types ltac:(destruct k;reflexivity))in Value.
 rewrite enable_shape !value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite X0TypeEnvironment.X0TypeEnvironment.x0_canonical_commit_type(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_type _(canonical_guards k))in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Zero in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 change(Some(andB(andB(andB[::true](Store.acc 8603%num(firrtl.LoCircuit.LoCircuit.current_values state)))[::false])[::true])=Some[::true])in Value.
 have Word:=Some_inj Value. have Heads:=f_equal(head false)Word.
 rewrite !UIntForwardingFacts.UIntForwardingFacts.head_andB in Heads.
 cbn[head]in Heads. rewrite ?andbF ?andbT in Heads. discriminate Heads.
Qed.
Theorem enabled_reference_reset_clear{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k:
 LoFormalVerification.LoFormalVerification.expr_true choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.PropertyEnable(number k))lo_module_0_ports lo_module_0_stmts(enable k)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Enabled.
 have TSource:=ActualReferenceReset.ActualReferenceReset.type_8604 view.
 have TReset:=ActualReferenceReset.ActualReferenceReset.type_8902 view.
 have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8902%num 8604%num 1 ltac:(apply ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_pending;cbn[ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_statements List.In];tauto)TReset.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view(cast_reset k)(@Ecast VarOrder.T AsUInt(@Eref VarOrder.T 8604%num))ltac:(apply pending;destruct k;cbn[cast_reset statements List.In];tauto).
 have[CastType CastValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in CastType,CastValue. rewrite TSource in CastType,CastValue.
 change(TE.vtyp(cast_reset k)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in CastType.
 change(Store.acc(cast_reset k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8604%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in CastValue.
 have Same:Store.acc(cast_reset k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)by rewrite CastValue Alias.
 have Width:size(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Alias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 destruct(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))as[|bit[|other rest]]eqn:Word;cbn[size]in Width;try discriminate.
 destruct bit;last reflexivity.
 have Compare:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view(guard k)(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T(cast_reset k))(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(apply pending;destruct k;cbn[guard cast_reset statements List.In];tauto).
 have[_ CompareValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Compare Logic.eq_refl.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in CompareValue. cbn[LoFirrtl.type_of_fexpr]in CompareValue. rewrite CastType Same ?Word in CompareValue.
 have GuardZero:Store.acc(guard k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by exact CompareValue.
 exfalso. exact(guard_off choices phase(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)k GuardZero Enabled).
Qed.
Theorem original_if_reset_clear{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k:
 Store.acc(NutProof.DUTTValCSRBindings.DUTTValCSRBindings.target k true)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 (is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->Store.acc(NutProof.ReferenceTValCSRBindings.ReferenceTValCSRBindings.output k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64) ->original k choices phase states.
Proof.
 move=>DUT Ref.
 rewrite original_shape. apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts(number k)choices phase(enable k)(@Eref VarOrder.T(predicate k))states x0_top_lookup x0_instance_free)).
 rewrite(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view). move=>Enabled.
 have Reset:=enabled_reference_reset_clear view k Enabled.
 have Original:=original_from_zero view k DUT(Ref Reset).
 rewrite original_shape in Original.
 have At:=proj1(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts(number k)choices phase(enable k)(@Eref VarOrder.T(predicate k))states x0_top_lookup x0_instance_free)Original.
 rewrite(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in At. exact(At Enabled).
Qed.
End TValCSRAssertionObservation.
Print Assumptions TValCSRAssertionObservation.original_from_zero.
