From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFCarryPCBindings IBFHalfwordPCContract FetchSequentialPCStep ActualSelectedNodeEquations TypeFlowCertificates.
Module IBFCarryPCStep.






Definition nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_9863;lo_module_0_stmt_9869;lo_module_0_stmt_9894;lo_module_0_stmt_9900;lo_module_0_stmt_9925;lo_module_0_stmt_9934;lo_module_0_stmt_9943].
Definition frontier:seq(VarOrder.T*fgtyp):=[::(51288%num,Fuint 39);(51299%num,Fuint 39)].
Definition targets:seq VarOrder.T:=[::51288%num;51299%num;51422%num;51351%num;51394%num;51366%num;51350%num;51337%num;51287%num].
Lemma certificate:TypeFlowCertificates.check_type_targets targets(Fuint 39)(TypeFlowCertificates.propagate_node_types nodes(TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition checked_old:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>TE.find 51288%num table==Some(Fuint 39)|None=>false end.
Lemma canonical_old:checked_old=true. Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma old_type:TE.vtyp 51288%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39.
Proof.
 destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=canonical_old. unfold checked_old in Check. rewrite Run in Check. move/eqP:Check=>Check.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run 51288%num(Fuint 39)Check).
Qed.
Lemma output_type:TE.vtyp 51299%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39.
Proof.
 have PC:=FetchQueueFields.FetchQueueFields.field_type view 46566%num(Fuint 39)ltac:(cbn[FetchQueueFields.FetchQueueFields.typed_fields List.In];tauto).
 have Right:=IBFHalfwordPCContract.IBFHalfwordPCContract.field_type view 51428%num(Fuint 39)ltac:(cbn[IBFHalfwordPCContract.IBFHalfwordPCContract.fields List.In];tauto).
 have PT:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,4)51427%num(@Emux VarOrder.T(@Eref VarOrder.T 51345%num)(@Eref VarOrder.T 46566%num)(@Eref VarOrder.T 51428%num))(erefl _)(erefl true)).
 cbn[LoFirrtl.type_of_fexpr]in PT. rewrite PC Right maxnn in PT.
 have VT:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,5)51426%num(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51427%num))(erefl _)(erefl true)).
 cbn[LoFirrtl.type_of_fexpr]in VT. rewrite PT in VT.
 have RT:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,6)51299%num(@Eref VarOrder.T 51426%num)(erefl _)(erefl true)).
 change(TE.vtyp 51299%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=TE.vtyp 51426%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))in RT.
 by rewrite VT in RT.
Qed.
Lemma type39 id:List.In id targets ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39.
Proof.
 move=>Member.
 have Front:TypeFlowCertificates.frontier_type_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)frontier.
 { constructor;first exact old_type. constructor;first exact output_type. constructor. }
 have Tags:all ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node nodes=true by reflexivity.
 have Pending:forall st,List.In st nodes ->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { move=>st InNodes. apply NutProof.IBFCarryPCBindings.IBFCarryPCBindings.control_equation_pending. cbn[nodes List.In]in InNodes. cbn[NutProof.IBFCarryPCBindings.IBFCarryPCBindings.control_equation_statements List.In]. tauto. }
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view nodes Tags Pending.
 have Types:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)nodes Facts.
 exact(TypeFlowCertificates.checked_type_targets_sound frontier nodes targets(Fuint 39) _ Front Types certificate id Member).
Qed.
Theorem actual_next:
 Store.acc 51288%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51287%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51288%num 39 46572%num NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_prefix NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_suffix NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_drive_prefix NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_drive_suffix NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_driver_body NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_split NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_drive_split NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_reg_member NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_before NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_after NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_drive_after.
 change(Some(Store.acc 51287%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=Some word)in Value.
 have Same:=Some_inj Value. by rewrite -Same in Next.
Qed.
Theorem normal_carry_next:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 ->
 Store.acc 51288%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(if is_zero(Store.acc 51334%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51288%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else
 if is_zero(Store.acc 51419%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&is_zero(Store.acc 51424%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51288%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>State.
 have ST:=DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view.
 have[_ Normal]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51345%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,101)51345%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 2)[::false;false])(@Eref VarOrder.T 51294%num))(erefl _)(erefl true))(erefl true).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Normal. cbn[LoFirrtl.type_of_fexpr]in Normal. rewrite ST State in Normal.
 change(Store.acc 51345%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Normal.
 have E0:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51287%num 51334%num 51337%num 51288%num ltac:(apply NutProof.IBFCarryPCBindings.IBFCarryPCBindings.control_equation_pending;cbn[NutProof.IBFCarryPCBindings.IBFCarryPCBindings.control_equation_statements List.In];tauto)ltac:(apply type39;cbn[targets List.In];tauto)old_type.
 have E1:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view(77,78)51337%num 51345%num 51351%num 51350%num 39(erefl _)(erefl true)ltac:(apply type39;cbn[targets List.In];tauto)ltac:(apply type39;cbn[targets List.In];tauto)ltac:(by rewrite Normal).
 have E2:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51351%num 51419%num 51299%num 51422%num ltac:(apply NutProof.IBFCarryPCBindings.IBFCarryPCBindings.control_equation_pending;cbn[NutProof.IBFCarryPCBindings.IBFCarryPCBindings.control_equation_statements List.In];tauto)output_type ltac:(apply type39;cbn[targets List.In];tauto).
 have E3:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51422%num 51424%num 51299%num 51288%num ltac:(apply NutProof.IBFCarryPCBindings.IBFCarryPCBindings.control_equation_pending;cbn[NutProof.IBFCarryPCBindings.IBFCarryPCBindings.control_equation_statements List.In];tauto)output_type old_type.
 rewrite actual_next E0 E1 E2 E3.
 case:(is_zero(Store.acc 51334%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));case:(is_zero(Store.acc 51419%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));case:(is_zero(Store.acc 51424%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));by rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem normal_carry_two_views {nextphase nextinputs nextstates}(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices nextphase states nextinputs nextstates):
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 ->
 Store.acc 51288%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=
 firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(if is_zero(Store.acc 51334%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51288%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else
 if is_zero(Store.acc 51419%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&is_zero(Store.acc 51424%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 51288%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>State.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after 51288%num 39 46572%num NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_prefix NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view)NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_split NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_after NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_pending_frame.
 by rewrite Carry(normal_carry_next State).
Qed.
End Actual.
Print Assumptions actual_next.
Print Assumptions normal_carry_next.
Print Assumptions normal_carry_two_views.
End IBFCarryPCStep.
