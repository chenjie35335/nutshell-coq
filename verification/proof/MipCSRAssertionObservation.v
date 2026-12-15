From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts LoRootInstances FastLoSegments NutCoreSegmentCertificates.
From NutProof Require DUTMipCSRBindings ReferenceMipCSRBindings DUTFrontendOpcodeBindings ReferenceMemoryZeroWriteValues MscratchWriteOwnerZero UIntNodeEquality GPRPhaseOriginalBindings GPRPhaseOriginalInitial ActualReferenceReset ActualReferenceResetBindings UIntForwardingFacts.
Module MipCSRAssertionObservation.
Module K.
Inductive kind:=SIP|MIP.
Definition reg(_:kind):VarOrder.T:= 41889%num.
Definition target(k:kind)(delay:bool):=if delay then N.succ(reg k)else reg k.
End K.







Definition number(k:K.kind):nat:=match k with K.SIP=>21|K.MIP=>35 end.
Definition dut(k:K.kind):VarOrder.T:=match k with K.SIP=>8511%num|K.MIP=>8511%num end.
Definition predicate(k:K.kind):VarOrder.T:=match k with K.SIP=>8658%num|K.MIP=>8686%num end.
Definition guard(k:K.kind):VarOrder.T:=match k with K.SIP=>8659%num|K.MIP=>8687%num end.
Definition cast_reset(k:K.kind):VarOrder.T:=match k with K.SIP=>8950%num|K.MIP=>8991%num end.
Definition enable(k:K.kind):fexpr VarOrder.T:=match k with K.SIP=>lo_assert_21_enable|K.MIP=>lo_assert_35_enable end.
Definition original(k:K.kind)choices phase states:Prop:=match k with K.SIP=>lo_assert_backend_wbu_checker_assert_76_21 choices phase states|K.MIP=>lo_assert_backend_wbu_checker_assert_62_35 choices phase states end.
Definition positions:seq nat:=[::21360;21423;21869;55554;55555;55556;55610;55611;55612;55834;55923;56252;56691].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_21360;lo_module_0_stmt_21423;lo_module_0_stmt_21869;lo_module_0_stmt_55554;lo_module_0_stmt_55555;lo_module_0_stmt_55556;lo_module_0_stmt_55610;lo_module_0_stmt_55611;lo_module_0_stmt_55612;lo_module_0_stmt_55834;lo_module_0_stmt_55923;lo_module_0_stmt_56252;lo_module_0_stmt_56691].
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filters:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Definition wires:seq(VarOrder.T*fgtyp):=[::(8511%num,Fuint 64);(8511%num,Fuint 64);(8951%num,Fuint 64);(8951%num,Fuint 64)].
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
 Store.acc(K.target k true)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->Store.acc(dut k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=>Current. have Zero:is_zero(Store.acc(K.target k true)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Current;exact(zeros_is_zero 64).
 have Out:is_zero(Store.acc(dut k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { destruct k;cbn[K.target K.reg dut N.succ]in Zero|-*.
 - have Z42019:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 42019%num 41890%num Zero(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42019%num(@Eref VarOrder.T 41890%num)ltac:(member)).
   have Z41648:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 41648%num 42019%num Z42019(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41648%num(@Eref VarOrder.T 42019%num)ltac:(member)).
   have Z8241:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8241%num 41648%num Z41648(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8241%num(@Eref VarOrder.T 41648%num)ltac:(member)).
   have Z7735:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 7735%num 8241%num Z8241(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7735%num(@Eref VarOrder.T 8241%num)ltac:(member)).
   have Z7736:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 7736%num 7735%num Z7735(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 7736%num(@Eref VarOrder.T 7735%num)ltac:(member)).
   have Z8510:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 8510%num 7736%num Z7736(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8510%num(@Eref VarOrder.T 7736%num)ltac:(member)).
   have Z8511:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8511%num 8510%num Z8510(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8511%num(@Eref VarOrder.T 8510%num)ltac:(member)).
   exact Z8511.
 - have Z42019:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 42019%num 41890%num Zero(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42019%num(@Eref VarOrder.T 41890%num)ltac:(member)).
   have Z41648:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 41648%num 42019%num Z42019(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41648%num(@Eref VarOrder.T 42019%num)ltac:(member)).
   have Z8241:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8241%num 41648%num Z41648(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8241%num(@Eref VarOrder.T 41648%num)ltac:(member)).
   have Z7735:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 7735%num 8241%num Z8241(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7735%num(@Eref VarOrder.T 8241%num)ltac:(member)).
   have Z7736:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 7736%num 7735%num Z7735(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 7736%num(@Eref VarOrder.T 7735%num)ltac:(member)).
   have Z8510:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.ref_zero view 8510%num 7736%num Z7736(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8510%num(@Eref VarOrder.T 7736%num)ltac:(member)).
   have Z8511:=NutProof.ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.connection_zero view 8511%num 8510%num Z8510(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8511%num(@Eref VarOrder.T 8510%num)ltac:(member)).
   exact Z8511.
 }
 have WireType:=wire_type view(dut k)(Fuint 64)ltac:(destruct k;cbn[dut wires List.In];tauto).
 have Shape:size(Store.acc(dut k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64.
 { destruct k;cbn[dut]in WireType|-*.
 - have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8511%num 8510%num 64 ltac:(member)WireType. by rewrite Alias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 - have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8511%num 8510%num 64 ltac:(member)WireType. by rewrite Alias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 }
 have Word:=is_zero_zeros Out. by rewrite Shape in Word.
Qed.
Theorem original_from_zero {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k:
 Store.acc(K.target k true)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->Store.acc 8951%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->original k choices phase states.
Proof.
 move=>DUT Ref. have DZero:=delayed_observed_zero view k DUT.
 have DT:=wire_type view(dut k)(Fuint 64)ltac:(destruct k;cbn[dut wires List.In];tauto).
 have RT:=wire_type view 8951%num(Fuint 64)ltac:(destruct k;cbn[wires List.In];tauto).
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view(predicate k)(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T(dut k))(@Eref VarOrder.T 8951%num))ltac:(apply pending;destruct k;cbn[predicate dut statements List.In];tauto).
 have Equal:Store.acc(dut k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 8951%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)by rewrite DZero Ref.
 have Predicate:=UIntNodeEquality.UIntNodeEquality.equal_node choices phase[::]_ _(predicate k)(dut k)8951%num 64 DT RT Equal Node.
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
 Store.acc(K.target k true)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 (is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->Store.acc 8951%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64) ->original k choices phase states.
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
End MipCSRAssertionObservation.
Print Assumptions MipCSRAssertionObservation.original_from_zero.
