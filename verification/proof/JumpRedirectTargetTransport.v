From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require JumpRedirectTargetBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone FetchSequentialPCStep FetchSequentialPCBindings FetchPCResetStallStep ReferenceRFStandardSourceLeaves.
Module JumpRedirectTargetTransport.








Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.pending;cbn[NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.statements List.In];tauto.
Ltac field:=apply NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.field_type;cbn[NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.fields List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma alias sink source:
 List.In(@Sfcnct VarOrder.T sink(@Eref VarOrder.T source))NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.statements ->
 List.In(sink,Fuint 39)NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.fields ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Member Typed. exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view sink source 39(NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.pending _ Member)(NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.field_type view _ _ Typed)). Qed.
Theorem actual_ex_priority:
 Store.acc 41701%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)
 (if is_zero(Store.acc 41765%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then
 firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(if is_zero(Store.acc 41764%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 41782%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 41783%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
 else Store.acc 41779%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have First:=NutProof.FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 41778%num 41764%num 41783%num 41782%num ltac:(member)ltac:(field)ltac:(field).
 have Last:=NutProof.FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 41701%num 41765%num 41779%num 41778%num ltac:(member)ltac:(field)ltac:(field).
 by rewrite Last First.
Qed.
Theorem actual_wb_next:
 Store.acc 7560%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)
 (if is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 7560%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 41701%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view 7560%num 39 1298%num NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.decl_prefix NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.decl_suffix NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.drive_prefix NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.drive_suffix(@Eref VarOrder.T 7559%num)NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.decl_split NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.drive_split NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.is_reg NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.decl_before NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.decl_after NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.drive_after.
 rewrite(firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value (@Eref VarOrder.T 7559%num)choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody 7560%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Logic.eq_refl)in Value.
 injection Value as Word. rewrite -Word in Next.
 have Select:=NutProof.FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 7559%num 8256%num 8314%num 7560%num ltac:(member)ltac:(field)ltac:(field).
 have Source:=alias 8314%num 41701%num ltac:(cbn[NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.statements List.In];tauto)ltac:(cbn[NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.fields List.In];tauto).
 change(Store.acc 7560%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 7559%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next.
 rewrite Next Select NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent Source.
 case:(is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 exact(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent 39 _).
Qed.
Theorem actual_wb_to_ifu:
 Store.acc 46586%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 7560%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(alias 46586%num 1328%num ltac:(cbn[NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.statements List.In];tauto)ltac:(cbn[NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.fields List.In];tauto))
 (alias 1328%num 1327%num ltac:(cbn[NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.statements List.In];tauto)ltac:(cbn[NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.fields List.In];tauto))
 (alias 1327%num 8161%num ltac:(cbn[NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.statements List.In];tauto)ltac:(cbn[NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.fields List.In];tauto))
 (alias 8161%num 7917%num ltac:(cbn[NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.statements List.In];tauto)ltac:(cbn[NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.fields List.In];tauto))
 (alias 7917%num 7560%num ltac:(cbn[NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.statements List.In];tauto)ltac:(cbn[NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.fields List.In];tauto))!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 reflexivity.
Qed.
End Actual.
Theorem captured_target_to_ifu choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 46586%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)
 (if is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then Store.acc 7560%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)else Store.acc 41701%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after 7560%num 39 1298%num NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.decl_prefix NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.decl_split NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.decl_after NutProof.JumpRedirectTargetBindings.JumpRedirectTargetBindings.pending_frame.
 by rewrite(actual_wb_to_ifu after)Carry(actual_wb_next before)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem effective_redirect_lowbit choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 46594%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 is_zero(Store.acc 51626%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
 is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
 extract 0 0(Store.acc 51583%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=extract 0 0(Store.acc 7560%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 move=>Reset Update Redirect.
 have First:=NutProof.FetchSequentialPCStep.FetchSequentialPCStep.mux39 before 51576%num 46584%num 46586%num 51637%num
 ltac:(apply NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.control_equation_pending;cbn[NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.control_equation_statements List.In];tauto)
 ltac:(apply NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.field_type;cbn[NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.fields List.In];tauto)ltac:(apply NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.field_type;cbn[NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.fields List.In];tauto).
 have Last:=NutProof.FetchSequentialPCStep.FetchSequentialPCStep.mux39 before 51582%num 51626%num 51576%num 51583%num
 ltac:(apply NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.control_equation_pending;cbn[NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.control_equation_statements List.In];tauto)
 ltac:(apply NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.field_type;cbn[NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.fields List.In];tauto)ltac:(apply NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.field_type;cbn[NutProof.FetchSequentialPCBindings.FetchSequentialPCBindings.fields List.In];tauto).
 rewrite(FetchPCResetStallStep.FetchPCResetStallStep.two_views choices p0 p1 older i0 s0 i1 s1 before after)Reset Last Update First Redirect(actual_wb_to_ifu before)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
 (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 0 0 39 _ Logic.eq_refl).
 reflexivity.
Qed.
Print Assumptions effective_redirect_lowbit.
End JumpRedirectTargetTransport.
