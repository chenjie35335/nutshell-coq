From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts LoRootInstances.
From NutProof Require GPRPhaseOriginalBindings RFPhaseCorrespondence RFPhaseIndexedReadBridge DUTRFCheckerObservation DUTRFCheckerObservationTypes ReferenceRFCheckerObservation ReferenceRFSharedRegisterView ReferenceRFSharedInvalidHold ReferenceRFSharedTypeCertificates UIntNodeEquality ActualReferenceReset ActualReferenceResetBindings MemoryQueueStateCarry MemoryWidthInitialInactiveSnapshot MemoryWidthInitialInactiveValues CheckerValidInitialization ReferenceValidCommit ReferenceValidTypes.
Module GPRPhaseOriginalAssertions.








Local Opaque lo_module_0_stmts lo_module_0_ports.
Lemma enable_bits choices phase state r:List.In r GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows ->
 LoFormalVerification.LoFormalVerification.expr_true choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.number r))lo_module_0_ports lo_module_0_stmts(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.enable r)state ->
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8603%num(LoCircuit.LoCircuit.current_values state))=[::true] /\
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.guard r)(LoCircuit.LoCircuit.current_values state))=[::true].
Proof.
 move=>Member[_ Value].
 have GT:=GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_type _ (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_guards Member).
 have CT:=X0TypeEnvironment.X0TypeEnvironment.x0_canonical_commit_type.
 change(LoFormalExpr.LoFormalExpr.formal_value choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.number r))(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.enable r)(LoCircuit.LoCircuit.current_values state)X0TypeEnvironment.X0TypeEnvironment.canonical_types=Some[::true])in Value.
 remember X0TypeEnvironment.X0TypeEnvironment.canonical_types as table eqn:Table.

 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.enable r)choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.number r))(LoCircuit.LoCircuit.current_values state)table Logic.eq_refl)in Value.
 unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.enable in Value. rewrite !value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite CT GT in Value.
 change(Some(LoFirrtl.ebinop_op Band(Fuint 1)(Fuint 1)(LoFirrtl.ebinop_op Band(Fuint 1)(Fuint 1)(LoFirrtl.ebinop_op Band(Fuint 1)(Fuint 1)[::true](Store.acc 8603%num(LoCircuit.LoCircuit.current_values state)))(Store.acc(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.guard r)(LoCircuit.LoCircuit.current_values state)))[::true])=Some[::true])in Value.
 remember(Store.acc 8603%num(LoCircuit.LoCircuit.current_values state))as commit.
 remember(Store.acc(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.guard r)(LoCircuit.LoCircuit.current_values state))as guard.
 cbn[LoFirrtl.ebinop_op]in Value.
 destruct commit as[|bit tail];destruct guard as[|guardbit guardtail];try discriminate Value.
 all:try(destruct bit);try(destruct guardbit);try discriminate Value.
 all:split;rewrite x0_fit_one;reflexivity.
Qed.

Lemma node_member r st:List.In r GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows ->List.In st[::GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.predicate_node r;GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.cast_node r;GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.guard_node r] ->List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. exact (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.descriptor_pending r st). Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem enabled_reference_reset_clear r:List.In r GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows ->
 LoFormalVerification.LoFormalVerification.expr_true choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.number r))lo_module_0_ports lo_module_0_stmts(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.enable r)(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Member Enabled. have[_ Bit]:=enable_bits choices phase(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)r Member Enabled.
 have CastNode:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (node_member r _ Member(or_intror(or_introl Logic.eq_refl))).
 change(LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.cast r)(@Ecast VarOrder.T AsUInt(@Eref VarOrder.T 8604%num)))in CastNode.
 have[CastType CastValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ CastNode Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in CastType,CastValue. rewrite(ActualReferenceReset.ActualReferenceReset.type_8604 view)in CastType,CastValue.
 change(Store.acc(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.cast r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8604%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in CastValue.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (node_member r _ Member(or_intror(or_intror(or_introl Logic.eq_refl)))).
 change(LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.guard r)(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.cast r))(@Econst VarOrder.T(Fuint 1)[::false])))in Node.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Node Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite CastType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 have Width:size(Store.acc(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.cast r)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite CastValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 cbn[LoFirrtl.ebinop_op LoFirrtl.binop_bcmp LoCircuit.LoCircuit.value]in Value. rewrite Width /= subnn zext0 in Value.
 change(Store.acc(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::Store.acc(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.cast r)(ActualRegisterLane.ActualRegisterLane.lane_store view)==[::false]])in Value.
 change(LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true])in Bit. rewrite Value in Bit.
 have Zero:Store.acc(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.cast r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { apply/eqP. by injection Bit. }
 have Wire:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8902%num 8604%num 1 ltac:(apply ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_pending;cbn[ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_statements List.In];tauto)(ActualReferenceReset.ActualReferenceReset.type_8902 view).
 by rewrite Wire -CastValue Zero.
Qed.
Lemma reference_next_clear p:List.In p ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes ->is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.next_output p)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Member Reset.
 have[_ ResetID]:=ReferenceRFSharedInvalidHold.ReferenceRFSharedInvalidHold.controls p Member.
 have[ZeroType _]:=ReferenceRFSharedInvalidHold.ReferenceRFSharedInvalidHold.lane_zero p view Member.
 have[PortType _]:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.lane_types p view Member.
 have[word[Driver Next]]:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_next_driver p choices phase previous inputs states view Member.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_driver p)choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p))(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Logic.eq_refl)in Driver.
 have Word:=Some_inj Driver. rewrite -Word in Next.
 unfold ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_driver in Next.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64(@Eref VarOrder.T(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_reset p))(@Eref VarOrder.T(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.zero_node p))(@Eref VarOrder.T(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.next_output p))(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)ZeroType PortType) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ResetID Reset in Next.
 exact Next.
Qed.
Theorem aliases_equal_from_phase r:List.In r GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.dut r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.reference r)(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Member Phase Reset.
 have[Positive[Bound[DUT[Bank[Ref Typed]]]]]:=proj1(List.Forall_forall _ _)GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.metadata r Member.
 have[DM RM]:=RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.pair_members(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.index r)Positive Bound.
 have MM:=ReferenceRFActiveEffect.ReferenceRFActiveEffect.lane_member _ RM.
 have IndexMember:List.In(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.index r)DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.indices.
 { apply DUTRFCheckerObservation.DUTRFCheckerObservation.mem_in. rewrite mem_iota. apply/andP;split;assumption. }
 have[PI[RI Register]]:=proj1(List.Forall_forall _ _)RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.paired_fields _ IndexMember.
 have Equal:=Phase _ _ DM RM ltac:(by rewrite PI RI).
 have Left:=DUTRFCheckerObservation.DUTRFCheckerObservation.checker_from_bank view(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.index r)IndexMember.
 have Right:=ReferenceRFCheckerObservation.ReferenceRFCheckerObservation.checker_from_reference_next view _ MM.
 have Next:=reference_next_clear _ MM Reset.
 have NextWidth:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_next_width _ choices phase previous inputs states view MM.
 rewrite DUT Bank in Left. rewrite Ref in Right.
 rewrite Left Right -Next.
 change(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register(RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.dut_lane(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.index r)))(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference(RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.reference_lane(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.index r))))(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
 rewrite Equal. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ NextWidth).
Qed.
Theorem predicate_from_phase r:List.In r GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 LoFormalVerification.LoFormalVerification.expr_true choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.number r))lo_module_0_ports lo_module_0_stmts(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.enable r)(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 Store.acc(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.predicate r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Member Phase Enabled.
 have[Positive[Bound[DUT[Bank[Ref Typed]]]]]:=proj1(List.Forall_forall _ _)GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.metadata r Member.
 have[DM RM]:=RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.pair_members(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.index r)Positive Bound. have MM:=ReferenceRFActiveEffect.ReferenceRFActiveEffect.lane_member _ RM.
 have DT:=DUTRFCheckerObservationTypes.DUTRFCheckerObservationTypes.field_type view _ (DUTRFCheckerObservation.DUTRFCheckerObservation.mem_in _ _ _ Typed).
 have RT:=ReferenceRFCheckerObservation.ReferenceRFCheckerObservation.port_type view _ MM. rewrite Ref in RT.
 have Reset:=enabled_reference_reset_clear r Member Enabled.
 have Equal:=aliases_equal_from_phase r Member Phase Reset.
 exact(UIntNodeEquality.UIntNodeEquality.equal_node choices phase[::]_ _ (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.predicate r)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.dut r)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.reference r)64 DT RT Equal(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (node_member r _ Member(or_introl Logic.eq_refl)))).
Qed.
Theorem descriptor_from_phase r:List.In r GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.original_assert(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.number r)choices phase states.
Proof.
 move=>Member Phase.
 rewrite(proj1(List.Forall_forall _ _)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.original_assertions choices phase states)r Member).
 apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.number r)choices phase(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.enable r)(@Eref VarOrder.T(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.predicate r))states x0_top_lookup x0_instance_free)).
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view). move=>Enabled.
 unfold LoFormalVerification.LoFormalVerification.expr_true. fold X0TypeEnvironment.X0TypeEnvironment.canonical_types. split.
 - exact(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_type _(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.canonical_predicates Member)).
 - change(Some(Store.acc(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.predicate r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=Some[::true]). by rewrite(predicate_from_phase r Member Phase Enabled).
Qed.
Theorem all_from_phase:RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->List.Forall(fun r=>GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.original_assert(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.number r)choices phase states)GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows.
Proof. move=>Phase. apply List.Forall_forall. move=>r Member. exact(descriptor_from_phase r Member Phase). Qed.
End Actual.
Theorem assert_46_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_51_46 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 46 31 8708%num 8709%num 9022%num 8538%num 9023%num 55510 55512 55511) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 0 right;left;reflexivity)Phase). Qed.
Theorem assert_47_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_50_47 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 47 30 8710%num 8711%num 9025%num 8540%num 9026%num 55506 55508 55507) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 1 right;left;reflexivity)Phase). Qed.
Theorem assert_48_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_49_48 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 48 29 8712%num 8713%num 9028%num 8542%num 9029%num 55502 55504 55503) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 2 right;left;reflexivity)Phase). Qed.
Theorem assert_49_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_48_49 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 49 28 8714%num 8715%num 9031%num 8544%num 9032%num 55498 55500 55499) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 3 right;left;reflexivity)Phase). Qed.
Theorem assert_50_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_47_50 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 50 27 8716%num 8717%num 9034%num 8546%num 9035%num 55494 55496 55495) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 4 right;left;reflexivity)Phase). Qed.
Theorem assert_51_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_46_51 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 51 26 8718%num 8719%num 9037%num 8548%num 9038%num 55490 55492 55491) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 5 right;left;reflexivity)Phase). Qed.
Theorem assert_52_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_45_52 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 52 25 8720%num 8721%num 9040%num 8550%num 9041%num 55486 55488 55487) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 6 right;left;reflexivity)Phase). Qed.
Theorem assert_53_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_44_53 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 53 24 8722%num 8723%num 9043%num 8552%num 9044%num 55482 55484 55483) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 7 right;left;reflexivity)Phase). Qed.
Theorem assert_54_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_43_54 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 54 23 8724%num 8725%num 9046%num 8554%num 9047%num 55478 55480 55479) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 8 right;left;reflexivity)Phase). Qed.
Theorem assert_55_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_42_55 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 55 22 8726%num 8727%num 9049%num 8556%num 9050%num 55474 55476 55475) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 9 right;left;reflexivity)Phase). Qed.
Theorem assert_56_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_41_56 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 56 21 8728%num 8729%num 9052%num 8558%num 9053%num 55470 55472 55471) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 10 right;left;reflexivity)Phase). Qed.
Theorem assert_57_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_40_57 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 57 20 8730%num 8731%num 9055%num 8560%num 9056%num 55466 55468 55467) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 11 right;left;reflexivity)Phase). Qed.
Theorem assert_58_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_39_58 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 58 19 8732%num 8733%num 9058%num 8562%num 9059%num 55462 55464 55463) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 12 right;left;reflexivity)Phase). Qed.
Theorem assert_59_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_38_59 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 59 18 8734%num 8735%num 9061%num 8564%num 9062%num 55458 55460 55459) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 13 right;left;reflexivity)Phase). Qed.
Theorem assert_60_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_37_60 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 60 17 8736%num 8737%num 9064%num 8566%num 9065%num 55454 55456 55455) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 14 right;left;reflexivity)Phase). Qed.
Theorem assert_61_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_36_61 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 61 16 8738%num 8739%num 9067%num 8568%num 9068%num 55450 55452 55451) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 15 right;left;reflexivity)Phase). Qed.
Theorem assert_62_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_35_62 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 62 15 8740%num 8741%num 9070%num 8570%num 9071%num 55446 55448 55447) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 16 right;left;reflexivity)Phase). Qed.
Theorem assert_63_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_34_63 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 63 14 8742%num 8743%num 9073%num 8572%num 9074%num 55442 55444 55443) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 17 right;left;reflexivity)Phase). Qed.
Theorem assert_64_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_33_64 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 64 13 8744%num 8745%num 9076%num 8574%num 9077%num 55438 55440 55439) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 18 right;left;reflexivity)Phase). Qed.
Theorem assert_65_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_32_65 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 65 12 8746%num 8747%num 9079%num 8576%num 9080%num 55434 55436 55435) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 19 right;left;reflexivity)Phase). Qed.
Theorem assert_66_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_31_66 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 66 11 8748%num 8749%num 9082%num 8578%num 9083%num 55430 55432 55431) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 20 right;left;reflexivity)Phase). Qed.
Theorem assert_67_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_30_67 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 67 10 8750%num 8751%num 9085%num 8580%num 9086%num 55426 55428 55427) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 21 right;left;reflexivity)Phase). Qed.
Theorem assert_68_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_29_68 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 68 9 8752%num 8753%num 9088%num 8582%num 9089%num 55422 55424 55423) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 22 right;left;reflexivity)Phase). Qed.
Theorem assert_69_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_28_69 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 69 8 8754%num 8755%num 9091%num 8584%num 9092%num 55418 55420 55419) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 23 right;left;reflexivity)Phase). Qed.
Theorem assert_70_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_27_70 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 70 7 8756%num 8757%num 9094%num 8586%num 9095%num 55414 55416 55415) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 24 right;left;reflexivity)Phase). Qed.
Theorem assert_71_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_26_71 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 71 6 8758%num 8759%num 9097%num 8588%num 9098%num 55410 55412 55411) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 25 right;left;reflexivity)Phase). Qed.
Theorem assert_72_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_25_72 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 72 5 8760%num 8761%num 9100%num 8590%num 9101%num 55406 55408 55407) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 26 right;left;reflexivity)Phase). Qed.
Theorem assert_73_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_24_73 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 73 4 8762%num 8763%num 9103%num 8592%num 9104%num 55402 55404 55403) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 27 right;left;reflexivity)Phase). Qed.
Theorem assert_74_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_23_74 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 74 3 8764%num 8765%num 9106%num 8594%num 9107%num 55398 55400 55399) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 28 right;left;reflexivity)Phase). Qed.
Theorem assert_75_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_22_75 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 75 2 8766%num 8767%num 9109%num 8596%num 9110%num 55394 55396 55395) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 29 right;left;reflexivity)Phase). Qed.
Theorem assert_76_from_phase {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->lo_assert_backend_wbu_checker_assert_21_76 choices phase states.
Proof. move=>Phase. exact(descriptor_from_phase view (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 76 1 8768%num 8769%num 9112%num 8598%num 9113%num 55390 55392 55391) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 30 right;left;reflexivity)Phase). Qed.
Print Assumptions all_from_phase.
End GPRPhaseOriginalAssertions.
