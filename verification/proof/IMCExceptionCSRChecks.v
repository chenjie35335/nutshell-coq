From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRootInstances LoExpressionFacts.
From NutProof Require MstatusObservation MstatusEnabledCheckerOwner DUTFrontendOpcodeBindings
 MscratchWriteOwnerZero UIntNodeEquality ActualReferenceReset ActualReferenceResetBindings
 MemoryWidthInitialInactiveSnapshot MemoryWidthInitialInactiveValues CheckerValidInitialization
 ReferenceValidTypes ReferenceValidCommit LoRunPrefixSamples.
From NutProof Require IMCExceptionEventCases.
Module IMCExceptionCSRChecks.
Inductive kind:=SStatus|MStatus.
Inductive row:=Status (k:kind)|STVal.
Definition number (k:row) := match k with Status SStatus=>23|Status MStatus=>39|STVal=>24 end.
Definition predicate (k:row) := match k with Status SStatus=>8662%num|Status MStatus=>8694%num|STVal=>8664%num end.
Definition guard (k:row) := match k with Status SStatus=>8663%num|Status MStatus=>8695%num|STVal=>8665%num end.
Definition cast_reset (k:row) := match k with Status SStatus=>8956%num|Status MStatus=>9002%num|STVal=>8959%num end.
Definition enable (k:row) := match k with
 |Status SStatus=>lo_assert_23_enable|Status MStatus=>lo_assert_39_enable|STVal=>lo_assert_24_enable end.
Definition original (k:row) choices phase states : Prop := match k with
 |Status SStatus=>lo_assert_backend_wbu_checker_assert_74_23 choices phase states
 |Status MStatus=>lo_assert_backend_wbu_checker_assert_58_39 choices phase states
 |STVal=>lo_assert_backend_wbu_checker_assert_73_24 choices phase states end.
Definition positions:seq nat:=[::55538;55539;55540;55598;55599;55600;55602;55603;55604].
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_55538;lo_module_0_stmt_55539;lo_module_0_stmt_55540;
 lo_module_0_stmt_55598;lo_module_0_stmt_55599;lo_module_0_stmt_55600;
 lo_module_0_stmt_55602;lo_module_0_stmt_55603;lo_module_0_stmt_55604].
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filters:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Lemma canonical_predicates k:IMCExceptionEventCases.IMCExceptionEventCases.canonical_field(predicate k)=true.
Proof. destruct k as [[|]|];vm_compute;reflexivity. Qed.
Lemma canonical_guards k:IMCExceptionEventCases.IMCExceptionEventCases.canonical_field(guard k)=true.
Proof. destruct k as [[|]|];vm_compute;reflexivity. Qed.
Lemma original_shape k choices phase states:original k choices phase states=
 LoFormalVerification.LoFormalVerification.all_instances generated_lo_circuit 0%num(number k)choices phase(enable k)(@Eref VarOrder.T(predicate k))states.
Proof. destruct k as [[|]|];reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma pending st:List.In st statements ->List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold LoCircuit.LoCircuit.pending;apply List.filter_In;split.
 - rewrite -slice in Member.
   apply(DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts positions).
   + move=>n In. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds In).
   + exact Member.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filters Member).
Qed.
Lemma enable_shape k:enable k=
 @Eprim_binop VarOrder.T Band(@Eprim_binop VarOrder.T Band(@Eprim_binop VarOrder.T Band(@Econst VarOrder.T(Fuint 1)[::true])(@Eref VarOrder.T 8603%num))(@Eref VarOrder.T(guard k)))(@Econst VarOrder.T(Fuint 1)[::true]).
Proof. destruct k as [[|]|];reflexivity. Qed.
Lemma enable_bits choices phase state k:
 LoFormalVerification.LoFormalVerification.expr_true choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(number k))lo_module_0_ports lo_module_0_stmts (enable k) state ->
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8603%num(LoCircuit.LoCircuit.current_values state))=[::true] /\
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc (guard k)(LoCircuit.LoCircuit.current_values state))=[::true].
Proof.
 move=>[_ Value].
 have GT:=IMCExceptionEventCases.IMCExceptionEventCases.canonical_type _(canonical_guards k).
 have CT:=X0TypeEnvironment.X0TypeEnvironment.x0_canonical_commit_type.
 change(LoFormalExpr.LoFormalExpr.formal_value choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(number k))(enable k)(LoCircuit.LoCircuit.current_values state)X0TypeEnvironment.X0TypeEnvironment.canonical_types=Some[::true])in Value.
 remember X0TypeEnvironment.X0TypeEnvironment.canonical_types as table eqn:Table.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value (enable k) choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(number k))(LoCircuit.LoCircuit.current_values state)table ltac:(destruct k as [[|]|];reflexivity))in Value.
 rewrite enable_shape in Value. rewrite !value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite CT GT in Value.
 change(Some(LoFirrtl.ebinop_op Band(Fuint 1)(Fuint 1)(LoFirrtl.ebinop_op Band(Fuint 1)(Fuint 1)(LoFirrtl.ebinop_op Band(Fuint 1)(Fuint 1)[::true](Store.acc 8603%num(LoCircuit.LoCircuit.current_values state)))(Store.acc (guard k)(LoCircuit.LoCircuit.current_values state)))[::true])=Some[::true])in Value.
 remember(Store.acc 8603%num(LoCircuit.LoCircuit.current_values state))as commit.
 remember(Store.acc (guard k)(LoCircuit.LoCircuit.current_values state))as guard.
 cbn[LoFirrtl.ebinop_op]in Value.
 destruct commit as[|bit tail];destruct guard as[|guardbit guardtail];try discriminate Value.
 all:try(destruct bit);try(destruct guardbit);try discriminate Value.
 all:split;rewrite x0_fit_one;reflexivity.
Qed.
Theorem enabled_valid{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k:
 LoFormalVerification.LoFormalVerification.expr_true choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(number k))lo_module_0_ports lo_module_0_stmts(enable k)(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Enabled. have[Commit _]:=enable_bits choices phase(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)k Enabled.
 case Zero:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have ZCommit:is_zero(Store.acc 8603%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite -(MstatusEnabledCheckerOwner.MstatusEnabledCheckerOwner.checker_valid_wire view).
 have ZFit:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit(Fuint 1)_ ZCommit.
 rewrite Commit in ZFit. discriminate ZFit.
Qed.
(* A high enable forces the guard bit high. *)
Lemma guard_off choices phase state k:
 Store.acc(guard k)(LoCircuit.LoCircuit.current_values state)=[::false] ->
 ~LoFormalVerification.LoFormalVerification.expr_true choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(number k))lo_module_0_ports lo_module_0_stmts(enable k)state.
Proof.
 move=>Off Enabled. have [_ Guard]:=enable_bits choices phase state k Enabled.
 rewrite Off in Guard. discriminate Guard.
Qed.
Theorem enabled_reference_reset_clear{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k:
 LoFormalVerification.LoFormalVerification.expr_true choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(number k))lo_module_0_ports lo_module_0_stmts(enable k)(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Enabled.
 have TSource:=ActualReferenceReset.ActualReferenceReset.type_8604 view.
 have TReset:=ActualReferenceReset.ActualReferenceReset.type_8902 view.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8902%num 8604%num 1 ltac:(apply ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_pending;cbn[ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_statements List.In];tauto)TReset.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view(cast_reset k)(@Ecast VarOrder.T AsUInt(@Eref VarOrder.T 8604%num))ltac:(apply pending;destruct k as [[|]|];cbn[cast_reset statements List.In];tauto).
 have[CastType CastValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in CastType,CastValue. rewrite TSource in CastType,CastValue.
 change(TE.vtyp(cast_reset k)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in CastType.
 change(Store.acc(cast_reset k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8604%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in CastValue.
 have Same:Store.acc(cast_reset k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view)by rewrite CastValue Alias.
 have Width:size(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 destruct(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))as[|bit[|other rest]]eqn:Word;cbn[size]in Width;try discriminate.
 destruct bit;last reflexivity.
 have Compare:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view(guard k)(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T(cast_reset k))(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(apply pending;destruct k as [[|]|];cbn[guard cast_reset statements List.In];tauto).
 have[_ CompareValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Compare Logic.eq_refl.
 rewrite value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in CompareValue. cbn[LoFirrtl.type_of_fexpr]in CompareValue. rewrite CastType Same ?Word in CompareValue.
 have GuardZero:Store.acc(guard k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by exact CompareValue.
 exfalso. exact(guard_off choices phase(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)k GuardZero Enabled).
Qed.
(* Derive the comparison from two independent fixed register values. *)
Theorem status_from_reset_words {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) k :
 (LoFormalVerification.LoFormalVerification.expr_true choices phase [::]
    (LoFormalExpr.LoFormalExpr.PropertyEnable(number (Status k))) lo_module_0_ports lo_module_0_stmts
    (enable (Status k)) (ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
    LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 41902%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 64 6144 /\
    LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 9838%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 64 6144) ->
 original (Status k) choices phase states.
Proof.
 move=>Fixed.
 rewrite original_shape. apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts(number (Status k))choices phase(enable (Status k))(@Eref VarOrder.T(predicate (Status k)))states x0_top_lookup x0_instance_free)).
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view). move=>Enabled.
 have [DUT Ref]:=Fixed Enabled.
 have DT:=MstatusObservation.MstatusObservation.wire_type view 8525%num ltac:(cbn[MstatusObservationBindings.MstatusObservationBindings.wires List.In];tauto).
 have RT:=MstatusObservation.MstatusObservation.wire_type view 8957%num ltac:(cbn[MstatusObservationBindings.MstatusObservationBindings.wires List.In];tauto).
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view(predicate (Status k))(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 8525%num)(@Eref VarOrder.T 8957%num))ltac:(apply pending;destruct k;cbn[predicate statements List.In];tauto).
 have Equal:Store.acc 8525%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 8957%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { by rewrite(MstatusObservation.MstatusObservation.actual_delay_observed view)(MstatusObservation.MstatusObservation.actual_reference_observed view) DUT Ref. }
 have Predicate:=UIntNodeEquality.UIntNodeEquality.equal_node choices phase[::]_ _(predicate (Status k))8525%num 8957%num 64 DT RT Equal Node.
 split.
 - exact(IMCExceptionEventCases.IMCExceptionEventCases.canonical_type _(canonical_predicates (Status k))).
 - change(Some(Store.acc(predicate (Status k))(ActualRegisterLane.ActualRegisterLane.lane_store view))=Some[::true]). by rewrite Predicate.
Qed.
(* The initial commit connection depends only on the checker register. *)
Theorem initial_commit_zero choices inputs states actual:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 LoCircuit.LoCircuit.state_at[::]states=Some actual ->Store.acc 8603%num(LoCircuit.LoCircuit.current_values actual)=[::false].
Proof.
 move=>Initialize Root.
 have[view _]:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.successful_initial_view choices inputs states Initialize.
 have[state[Found[Current Next]]]:=CheckerValidInitialization.CheckerValidInitialization.initial_checker_valid_zero choices inputs states Initialize.
 have Same:state=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view.
 { rewrite(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view)in Found. injection Found. exact(fun Equal=>Logic.eq_sym Equal). }
 subst state.
 have Typ:=MemoryWidthInitialInactiveValues.MemoryWidthInitialInactiveValues.commit_wire_type view 8603%num ltac:(cbn[ReferenceValidTypes.reference_valid_runtime_wires List.In];tauto).
 have Connection:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.connections view 8603%num(@Eref VarOrder.T 8388%num)ltac:(apply ReferenceValidCommit.reference_valid_connection_pending;cbn[ReferenceValidCommit.reference_valid_connections List.In];tauto).
 have Word:=MemoryWidthInitialInactiveValues.MemoryWidthInitialInactiveValues.connection_one view 8603%num 8388%num Typ ltac:(unfold MemoryWidthInitialInactiveValues.MemoryWidthInitialInactiveValues.store;rewrite Current;reflexivity)Connection.
 have Equal:actual=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view.
 { rewrite(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view)in Root. injection Root. exact(fun Equal=>Logic.eq_sym Equal). }
 subst actual. exact Word.
Qed.
Theorem original_initial choices inputs states k:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->original k choices LoFormalExpr.LoFormalExpr.Initial states.
Proof.
 move=>Initialize.
 have[view _]:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.successful_initial_view choices inputs states Initialize.
 have Zero:=initial_commit_zero choices inputs states(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view)Initialize(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view).
 rewrite original_shape. apply(proj2(instance_free_all_instances_at_root 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts(number k)choices LoFormalExpr.LoFormalExpr.Initial(enable k)(@Eref VarOrder.T(predicate k))states x0_top_lookup x0_instance_free)).
 rewrite(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view). move=>Enabled.
 have[Commit _]:=enable_bits choices LoFormalExpr.LoFormalExpr.Initial _ k Enabled.
 rewrite Zero in Commit. discriminate Commit.
Qed.
Lemma sample_count inputs:size(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)=LoFormalCircuit.LoFormalCircuit.input_count inputs.
Proof. by rewrite /LoRunPrefixSamples.LoRunPrefixSamples.samples size_map size_iota. Qed.
Print Assumptions enabled_valid.
Print Assumptions enabled_reference_reset_clear.
Print Assumptions status_from_reset_words.
Print Assumptions original_initial.
Print Assumptions sample_count.
End IMCExceptionCSRChecks.
