From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require JumpRedirectTargetBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone FetchSequentialPCStep FetchSequentialPCBindings FetchPCResetStallStep ReferenceRFStandardSourceLeaves.
Module JumpRedirectTargetTransport.
Module B:=JumpRedirectTargetBindings.JumpRedirectTargetBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module FS:=FetchSequentialPCStep.FetchSequentialPCStep.
Module FB:=FetchSequentialPCBindings.FetchSequentialPCBindings.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Ltac field:=apply B.field_type;cbn[B.fields List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma alias sink source:
 List.In(@Sfcnct VarOrder.T sink(@Eref VarOrder.T source))B.statements ->
 List.In(sink,Fuint 39)B.fields ->
 Store.acc sink(A.lane_store view)=C.fit(Fuint 39)(Store.acc source(A.lane_store view)).
Proof. move=>Member Typed. exact(A.lane_reference_connection view sink source 39(B.pending _ Member)(B.field_type view _ _ Typed)). Qed.
Theorem actual_ex_priority:
 Store.acc 41701%num(A.lane_store view)=C.fit(Fuint 39)
 (if is_zero(Store.acc 41765%num(A.lane_store view))then
 C.fit(Fuint 39)(if is_zero(Store.acc 41764%num(A.lane_store view))then Store.acc 41782%num(A.lane_store view)else Store.acc 41783%num(A.lane_store view))
 else Store.acc 41779%num(A.lane_store view)).
Proof.
 have First:=FS.mux39 view 41778%num 41764%num 41783%num 41782%num ltac:(member)ltac:(field)ltac:(field).
 have Last:=FS.mux39 view 41701%num 41765%num 41779%num 41778%num ltac:(member)ltac:(field)ltac:(field).
 by rewrite Last First.
Qed.
Theorem actual_wb_next:
 Store.acc 7560%num(C.next_registers(V.view_state view))=C.fit(Fuint 39)
 (if is_zero(Store.acc 8256%num(A.lane_store view))then Store.acc 7560%num(A.lane_store view)else Store.acc 41701%num(A.lane_store view)).
Proof.
 have[word[Value Next]]:=A.lane_driver_value view 7560%num 39 1298%num B.decl_prefix B.decl_suffix B.drive_prefix B.drive_suffix(@Eref VarOrder.T 7559%num)B.decl_split B.drive_split B.is_reg B.decl_before B.decl_after B.drive_after.
 rewrite(F.invalid_free_value (@Eref VarOrder.T 7559%num)choices phase[::](F.ConnectionBody 7560%num)(A.lane_store view)(V.view_types view)Logic.eq_refl)in Value.
 injection Value as Word. rewrite -Word in Next.
 have Select:=FS.mux39 view 7559%num 8256%num 8314%num 7560%num ltac:(member)ltac:(field)ltac:(field).
 have Source:=alias 8314%num 41701%num ltac:(cbn[B.statements List.In];tauto)ltac:(cbn[B.fields List.In];tauto).
 change(Store.acc 7560%num(C.next_registers(V.view_state view))=C.fit(Fuint 39)(Store.acc 7559%num(A.lane_store view)))in Next.
 rewrite Next Select P.fit_idempotent Source.
 case:(is_zero(Store.acc 8256%num(A.lane_store view)));first reflexivity.
 exact(P.fit_idempotent 39 _).
Qed.
Theorem actual_wb_to_ifu:
 Store.acc 46586%num(A.lane_store view)=C.fit(Fuint 39)(Store.acc 7560%num(A.lane_store view)).
Proof.
 rewrite(alias 46586%num 1328%num ltac:(cbn[B.statements List.In];tauto)ltac:(cbn[B.fields List.In];tauto))
 (alias 1328%num 1327%num ltac:(cbn[B.statements List.In];tauto)ltac:(cbn[B.fields List.In];tauto))
 (alias 1327%num 8161%num ltac:(cbn[B.statements List.In];tauto)ltac:(cbn[B.fields List.In];tauto))
 (alias 8161%num 7917%num ltac:(cbn[B.statements List.In];tauto)ltac:(cbn[B.fields List.In];tauto))
 (alias 7917%num 7560%num ltac:(cbn[B.statements List.In];tauto)ltac:(cbn[B.fields List.In];tauto))!P.fit_idempotent.
 reflexivity.
Qed.
End Actual.
Theorem captured_target_to_ifu choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 Store.acc 46586%num(A.lane_store after)=C.fit(Fuint 39)
 (if is_zero(Store.acc 8256%num(A.lane_store before))then Store.acc 7560%num(A.lane_store before)else Store.acc 41701%num(A.lane_store before)).
Proof.
 have Carry:=A.lane_current_carry after 7560%num 39 1298%num B.decl_prefix B.decl_suffix(V.view_state before)(V.view_root before)B.decl_split B.decl_after B.pending_frame.
 by rewrite(actual_wb_to_ifu after)Carry(actual_wb_next before)P.fit_idempotent.
Qed.
Theorem effective_redirect_lowbit choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 46594%num(A.lane_store before))=true ->
 is_zero(Store.acc 51626%num(A.lane_store before))=false ->
 is_zero(Store.acc 46584%num(A.lane_store before))=false ->
 extract 0 0(Store.acc 51583%num(A.lane_store after))=extract 0 0(Store.acc 7560%num(A.lane_store before)).
Proof.
 move=>Reset Update Redirect.
 have First:=FS.mux39 before 51576%num 46584%num 46586%num 51637%num
 ltac:(apply FB.control_equation_pending;cbn[FB.control_equation_statements List.In];tauto)
 ltac:(apply FB.field_type;cbn[FB.fields List.In];tauto)ltac:(apply FB.field_type;cbn[FB.fields List.In];tauto).
 have Last:=FS.mux39 before 51582%num 51626%num 51576%num 51583%num
 ltac:(apply FB.control_equation_pending;cbn[FB.control_equation_statements List.In];tauto)
 ltac:(apply FB.field_type;cbn[FB.fields List.In];tauto)ltac:(apply FB.field_type;cbn[FB.fields List.In];tauto).
 rewrite(FetchPCResetStallStep.FetchPCResetStallStep.two_views choices p0 p1 older i0 s0 i1 s1 before after)Reset Last Update First Redirect(actual_wb_to_ifu before)!P.fit_idempotent P.fit_uint_low
 (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 0 0 39 _ Logic.eq_refl).
 reflexivity.
Qed.
Print Assumptions effective_redirect_lowbit.
End JumpRedirectTargetTransport.
