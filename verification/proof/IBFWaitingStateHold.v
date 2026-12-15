From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion ReferenceAddPathTypeMembers ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require ReferenceImmediateMuxSemantics.
From NutProof Require Import NutCoreStatic.
From NutProof Require IBFCarryAbsenceControl IBFIdleOddNoValid DUTIBFIdleSelection DUTIBFControlFields DUTIBFStateBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module IBFWaitingStateHold.








Definition nodes:seq firrtl.LoCircuit.LoCircuit.stmt := [::(@Snode VarOrder.T (51334%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (46488%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (51345%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; false]) (@Eref VarOrder.T (51294%num))));(@Snode VarOrder.T (51363%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; false]) (@Eref VarOrder.T (51294%num))));(@Snode VarOrder.T (51378%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (51294%num))));(@Snode VarOrder.T (51386%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (51294%num))));(@Snode VarOrder.T (51388%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46490%num)) (@Eref VarOrder.T (46226%num))));(@Snode VarOrder.T (51380%num) (@Emux VarOrder.T (@Eref VarOrder.T (51388%num)) (@Econst VarOrder.T (Fuint 2) [:: true; false]) (@Eref VarOrder.T (51294%num))));(@Snode VarOrder.T (51387%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46490%num)) (@Eref VarOrder.T (46226%num))));(@Snode VarOrder.T (51385%num) (@Emux VarOrder.T (@Eref VarOrder.T (51387%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) (@Eref VarOrder.T (51294%num))));(@Snode VarOrder.T (51379%num) (@Emux VarOrder.T (@Eref VarOrder.T (51386%num)) (@Eref VarOrder.T (51385%num)) (@Eref VarOrder.T (51294%num))));(@Snode VarOrder.T (51369%num) (@Emux VarOrder.T (@Eref VarOrder.T (51378%num)) (@Eref VarOrder.T (51380%num)) (@Eref VarOrder.T (51379%num))));(@Snode VarOrder.T (51354%num) (@Emux VarOrder.T (@Eref VarOrder.T (51363%num)) (@Eref VarOrder.T (51370%num)) (@Eref VarOrder.T (51369%num))));(@Snode VarOrder.T (51339%num) (@Emux VarOrder.T (@Eref VarOrder.T (51345%num)) (@Eref VarOrder.T (51355%num)) (@Eref VarOrder.T (51354%num))));(@Snode VarOrder.T (51293%num) (@Emux VarOrder.T (@Eref VarOrder.T (51334%num)) (@Eref VarOrder.T (51339%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false])))].
Definition positions:seq nat := [::9828;9829;9851;9855;9856;9906;9907;9909;9910;9914;9918;9923;9932;9941].
Definition source_at position := reference_type_position_statement (Nat.div position 128,Nat.modulo position 128).
Lemma rows : nodes=map source_at positions. Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (fun position=>ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position (Nat.div position 128,Nat.modulo position 128)) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma are_nodes : all(fun st=>match st with Snode _ _=>true|_=>false end)nodes=true. Proof. reflexivity. Qed.
Definition waiting_state(wait3:bool):=from_nat 2(if wait3 then 3 else 2).
Definition next_state(wait3 valid ready:bool):=if valid&&ready then from_nat 2(if wait3 then 0 else 1)else waiting_state wait3.
Definition front(wait3 valid ready:bool)(idle extra:bits):seq(VarOrder.T*(fgtyp*bits)):=
 [::(51294%num,(Fuint 2,waiting_state wait3));(51355%num,(Fuint 2,idle));(51370%num,(Fuint 2,extra));
 (46226%num,(Fuint 1,[::valid]));(46490%num,(Fuint 1,[::ready]));(46488%num,(Fuint 1,[::false]))].
Lemma certificate wait3 valid ready idle extra:
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51293%num(Fuint 2)(next_state wait3 valid ready)(ValueFlowCertificates.ValueFlowCertificates.run_value_flow(front wait3 valid ready idle extra)nodes)=true.
Proof. destruct wait3,valid,ready;vm_compute;reflexivity. Qed.
Lemma state_initial_known:51294%num \in nut_initial_known.
Proof. by rewrite/nut_initial_known mem_cat NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_reg_member orbT. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Lemma equations {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
Proof. apply List.Forall_forall. move=> st Member. have Node:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ are_nodes Member.
 rewrite rows in Member. apply List.in_map_iff in Member as[p[Same Member]].
 have Valid:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 destruct st;try discriminate. apply(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (Nat.div p 128,Nat.modulo p 128) _ _ Same Valid). Qed.
Lemma state_pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 51294%num)(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts)=true.
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=>Member.
 exact(nut_pending_targets_disjoint_initial_known 51294%num Member(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ state_initial_known)).
Qed.
Theorem actual_control{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)wait3:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=waiting_state wait3 ->
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=false ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 TE.vtyp 51293%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\ Store.acc 51293%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=waiting_state wait3.
Proof.
 move=>State NoFire Mask.
 have Valid:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46226%num 51301%num 1 ltac:(apply(NutProof.DUTIBFControlFields.DUTIBFControlFields.connection_pending 9979 46226%num 51301%num);cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have VW:size(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Valid NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[valid VWord]:=NutProof.IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ VW.
 have Ready:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46490%num 46489%num 1 ltac:(apply(NutProof.DUTIBFControlFields.DUTIBFControlFields.connection_pending 15636 46490%num 46489%num);cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have RW:size(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Ready NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[ready RWord]:=NutProof.IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ RW.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(front wait3 valid ready(Store.acc 51355%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 51370%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 { unfold front. repeat constructor.
   - exact(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view).
   - exact State.
   - exact(NutProof.IBFCarryAbsenceControl.IBFCarryAbsenceControl.control_type view 51355%num ltac:(cbn[NutProof.IBFCarryAbsenceControl.IBFCarryAbsenceControl.targets List.In];tauto)).
   - exact(NutProof.IBFCarryAbsenceControl.IBFCarryAbsenceControl.control_type view 51370%num ltac:(cbn[NutProof.IBFCarryAbsenceControl.IBFCarryAbsenceControl.targets List.In];tauto)).
   - exact(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46226%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto)).
   - exact VWord.
   - exact(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46490%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto)).
   - exact RWord.
   - exact(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46488%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto)).
   - exact Mask. }
 have[Typ Value]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::] _ _ Front(equations view)(certificate wait3 valid ready _ _).
 rewrite VWord RWord /= in NoFire.
 rewrite/next_state NoFire in Value. exact(conj Typ Value).
Qed.
Theorem actual_next{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)wait3:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=waiting_state wait3 ->
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=false ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 51294%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=waiting_state wait3.
Proof.
 move=>State NoFire Mask Reset. have[Typ Control]:=actual_control view wait3 State NoFire Mask.
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51294%num 2 46572%num NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_suffix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_reg_member NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_before NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_after.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 51294%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true))in Value.
 unfold NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body in Value. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite Typ !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Reset Control in Value.
 change(Some(waiting_state wait3)=Some word)in Value. have Word:=Some_inj Value.
 rewrite Next -Word. destruct wait3;reflexivity.
Qed.
Theorem actual_two_views choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)wait3:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=waiting_state wait3 ->
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)))=false ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=waiting_state wait3.
Proof.
 move=>State NoFire Mask Reset.
 rewrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after 51294%num 2 46572%num NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after state_pending_frame).
 exact(actual_next before wait3 State NoFire Mask Reset).
Qed.
Print Assumptions actual_two_views.
End IBFWaitingStateHold.
