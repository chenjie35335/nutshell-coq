From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require MemoryWidthInitialInactiveSnapshot CheckerValidInitialization ScalarNodeProjection UIntHeadZero UIntForwardingFacts ReferenceValidTypes ReferenceValidCommit ReferenceMemoryValidBindings ParameterizedRFTransitionCone.
Module MemoryWidthInitialInactiveValues.
Definition store {choices inputs states}(view:MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.initial_view choices inputs states):Store.t:=LoCircuit.LoCircuit.current_values(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view).
Section Initial.
Context {choices inputs states}(view:MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.initial_view choices inputs states).
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma wire_type identifier typ:
 TE.vtyp identifier(LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)=typ ->
 all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside identifier)(LoCircuit.LoCircuit.pending lo_module_0_stmts)=true ->
 TE.vtyp identifier(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.types view)=typ.
Proof.
 move=> Initial Outside.
 have Frame:TE.find identifier(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.types view)=TE.find identifier(LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts).
 { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame;[exact(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.settle view)|exact Outside]. }
 have Converted:=type_find_congruence identifier _ _ Frame. rewrite Converted. exact Initial.
Qed.
Lemma commit_wire_type identifier:List.In(identifier,Fuint 1)ReferenceValidTypes.reference_valid_runtime_wires ->TE.vtyp identifier(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.types view)=Fuint 1.
Proof.
 move=> Member.
 have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceValidTypes.reference_valid_runtime_initial_types Member.
 have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceValidTypes.reference_valid_runtime_outside_pending Member.
 cbn[X0TypeEnvironment.X0TypeEnvironment.wire_initial_check]in Initial. move/eqP:Initial=>Initial.
 exact(wire_type identifier(Fuint 1)Initial Outside).
Qed.
Lemma valid_wire_type identifier:List.In(identifier,Fuint 1)ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.wires ->TE.vtyp identifier(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.types view)=Fuint 1.
Proof.
 move=> Member.
 have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.initial_types Member.
 have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.outside_pending Member.
 cbn[X0TypeEnvironment.X0TypeEnvironment.wire_initial_check]in Initial. move/eqP:Initial=>Initial.
 exact(wire_type identifier(Fuint 1)Initial Outside).
Qed.
Lemma connection_head sink source:
 head false(Store.acc source(store view))=false ->
 X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices LoFormalExpr.LoFormalExpr.Initial[::](MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.types view)(store view)sink(@Eref VarOrder.T source) ->
 head false(Store.acc sink(store view))=false.
Proof.
 move=> Head[word[Value Sink]]. change(Some(Store.acc source(store view))=Some word)in Value.
 injection Value as Same. rewrite Sink -Same. exact(UIntHeadZero.UIntHeadZero.head_fit _ _ Head).
Qed.
Lemma connection_one sink source:
 TE.vtyp sink(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.types view)=Fuint 1 ->head false(Store.acc source(store view))=false ->
 X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices LoFormalExpr.LoFormalExpr.Initial[::](MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.types view)(store view)sink(@Eref VarOrder.T source) ->
 Store.acc sink(store view)=[::false].
Proof.
 move=> Typ Head[word[Value Sink]]. change(Some(Store.acc source(store view))=Some word)in Value.
 injection Value as Same. rewrite Sink -Same Typ UIntForwardingFacts.UIntForwardingFacts.fit_one_head Head. reflexivity.
Qed.
Lemma reference_head sink source:
 head false(Store.acc source(store view))=false ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices LoFormalExpr.LoFormalExpr.Initial[::](MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.types view)(store view)sink(@Eref VarOrder.T source) ->
 head false(Store.acc sink(store view))=false.
Proof.
 move=> Head Node. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. rewrite Value. exact(UIntHeadZero.UIntHeadZero.head_fit _ _ Head).
Qed.
Lemma selected_false_head sink guard lhs rhs:
 Store.acc guard(store view)=[::false] ->TE.vtyp rhs(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.types view)=Fuint 1 ->Store.acc rhs(store view)=[::false] ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices LoFormalExpr.LoFormalExpr.Initial[::](MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.types view)(store view)sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)) ->
 head false(Store.acc sink(store view))=false.
Proof.
 move=> Guard Typ False Node. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Typ !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Guard False in Value.
 rewrite Value. apply UIntHeadZero.UIntHeadZero.head_fit.
 destruct(TE.vtyp lhs(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.types view));reflexivity.
Qed.
Hypothesis Initialize:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states.
Theorem checker_zero:Store.acc 9772%num(store view)=[::false].
Proof.
 have[actual[Root[Current Next]]]:=CheckerValidInitialization.CheckerValidInitialization.initial_checker_valid_zero choices inputs states Initialize.
 have Same:actual=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.state view.
 { rewrite(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view)in Root. injection Root. exact(fun Equal=>Logic.eq_sym Equal). }
 subst actual.
 have T8603:=commit_wire_type 8603%num ltac:(cbn[ReferenceValidTypes.reference_valid_runtime_wires List.In];tauto).
 have T8900:=commit_wire_type 8900%num ltac:(cbn[ReferenceValidTypes.reference_valid_runtime_wires List.In];tauto).
 have T9772:=commit_wire_type 9772%num ltac:(cbn[ReferenceValidTypes.reference_valid_runtime_wires List.In];tauto).
 have C8603:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.connections view 8603%num(@Eref VarOrder.T 8388%num)ltac:(apply ReferenceValidCommit.reference_valid_connection_pending;cbn[ReferenceValidCommit.reference_valid_connections List.In];tauto).
 have V8603:=connection_one 8603%num 8388%num T8603 ltac:(unfold store;rewrite Current;reflexivity) C8603.
 have C8900:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.connections view 8900%num(@Eref VarOrder.T 8603%num)ltac:(apply ReferenceValidCommit.reference_valid_connection_pending;cbn[ReferenceValidCommit.reference_valid_connections List.In];tauto).
 have V8900:=connection_one 8900%num 8603%num T8900 ltac:(rewrite V8603;reflexivity) C8900.
 have C9772:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.connections view 9772%num(@Eref VarOrder.T 8900%num)ltac:(apply ReferenceValidCommit.reference_valid_connection_pending;cbn[ReferenceValidCommit.reference_valid_connections List.In];tauto).
 exact(connection_one 9772%num 8900%num T9772 ltac:(rewrite V8900;reflexivity) C9772).
Qed.
Theorem store_valid_zero:Store.acc 8774%num(store view)=[::false].
Proof.
 have Node0:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.nodes view 14684%num(@Econst VarOrder.T(Fuint 1)[::false])(ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 0 Logic.eq_refl).
 have[Typ0 Word0]:=ScalarNodeProjection.ScalarNodeProjection.constant_node _ _ _ _ _ 14684%num 1[::false]Logic.eq_refl Node0.
 have Mux:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.nodes view 14544%num(@Emux VarOrder.T(@Eref VarOrder.T 9772%num)(@Eref VarOrder.T 14685%num)(@Eref VarOrder.T 14684%num))(ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 12 Logic.eq_refl).
 have HeadMux:=selected_false_head 14544%num 9772%num 14685%num 14684%num checker_zero Typ0 Word0 Mux.
 have Ref:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.nodes view 10272%num(@Eref VarOrder.T 14544%num)(ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 13 Logic.eq_refl).
 have HeadRef:=reference_head 10272%num 14544%num HeadMux Ref.
 have TW:=valid_wire_type 10054%num ltac:(cbn[ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.wires List.In];tauto).
 have CW:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.connections view 10054%num(@Eref VarOrder.T 10272%num)(ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 14 Logic.eq_refl).
 have WordW:=connection_one 10054%num 10272%num TW HeadRef CW.
 have TO:=valid_wire_type 8774%num ltac:(cbn[ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.wires List.In];tauto).
 have CO:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.connections view 8774%num(@Eref VarOrder.T 10054%num)(ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 15 Logic.eq_refl).
 exact(connection_one 8774%num 10054%num TO ltac:(rewrite WordW;reflexivity) CO).
Qed.
Theorem load_valid_zero:Store.acc 8781%num(store view)=[::false].
Proof.
 have Node0:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.nodes view 14714%num(@Econst VarOrder.T(Fuint 1)[::false])(ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 16 Logic.eq_refl).
 have[Typ0 Word0]:=ScalarNodeProjection.ScalarNodeProjection.constant_node _ _ _ _ _ 14714%num 1[::false]Logic.eq_refl Node0.
 have Mux:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.nodes view 14546%num(@Emux VarOrder.T(@Eref VarOrder.T 9772%num)(@Eref VarOrder.T 14715%num)(@Eref VarOrder.T 14714%num))(ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 34 Logic.eq_refl).
 have HeadMux:=selected_false_head 14546%num 9772%num 14715%num 14714%num checker_zero Typ0 Word0 Mux.
 have Ref:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.nodes view 10275%num(@Eref VarOrder.T 14546%num)(ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 35 Logic.eq_refl).
 have HeadRef:=reference_head 10275%num 14546%num HeadMux Ref.
 have TW:=valid_wire_type 10057%num ltac:(cbn[ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.wires List.In];tauto).
 have CW:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.connections view 10057%num(@Eref VarOrder.T 10275%num)(ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 36 Logic.eq_refl).
 have WordW:=connection_one 10057%num 10275%num TW HeadRef CW.
 have TO:=valid_wire_type 8781%num ltac:(cbn[ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.wires List.In];tauto).
 have CO:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.connections view 8781%num(@Eref VarOrder.T 10057%num)(ReferenceMemoryValidBindings.ReferenceMemoryValidBindings.statement_by_index 37 Logic.eq_refl).
 exact(connection_one 8781%num 10057%num TO ltac:(rewrite WordW;reflexivity) CO).
Qed.
End Initial.
Print Assumptions checker_zero.
Print Assumptions store_valid_zero.
Print Assumptions load_valid_zero.
End MemoryWidthInitialInactiveValues.
