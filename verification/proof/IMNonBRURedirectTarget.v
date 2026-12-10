From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts OriginalX0Assertion.
From NutProof Require FetchRedirectLiveWBOwner WBRedirectCapture DUTTrapRedirect JumpRedirectTargetTransport ALUPredictionAgreement EffectiveWriteIntent ReferenceImmediateMuxSemantics.
From NutProof Require MOURedirectTarget MOUWritebackPCBindings WBUPCContract IMBRUNoRedirectControl.
Module IMNonBRURedirectTarget.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=LoCircuit.LoCircuit.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module B:=FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.
Module Trap:=DUTTrapRedirect.DUTTrapRedirect.
Module TB:=DUTTrapRedirectBindings.DUTTrapRedirectBindings.
Module AP:=ALUPredictionAgreement.ALUPredictionAgreement.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module PC:=MOUWritebackPCBindings.MOUWritebackPCBindings.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Theorem actual_redirect_raw{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 46584%num(A.lane_store view)=[::true] ->Store.acc 7915%num(A.lane_store view)=[::true].
Proof.
 move=>Redirect.
 have[raw Raw]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 7915%num 7556%num ltac:(apply B.pending;cbn[B.statements List.In];tauto)ltac:(apply B.field_type;cbn[B.fields List.In];tauto).
 have Gate:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 8609%num 7915%num 7921%num raw(T.active(A.lane_store view)7921%num)ltac:(apply B.pending;cbn[B.statements List.In];tauto)ltac:(apply B.field_type;cbn[B.fields List.In];tauto)ltac:(apply B.field_type;cbn[B.fields List.In];tauto)Raw(T.wb_valid_boolean view).
 have Route:Store.acc 46584%num(A.lane_store view)=C.fit(Fuint 1)(Store.acc 8609%num(A.lane_store view)).
 { rewrite(A.lane_reference_connection view 46584%num 1324%num 1 ltac:(apply B.pending;cbn[B.statements List.In];tauto)ltac:(apply B.field_type;cbn[B.fields List.In];tauto))
   (A.lane_reference_connection view 1324%num 1323%num 1 ltac:(apply B.pending;cbn[B.statements List.In];tauto)ltac:(apply B.field_type;cbn[B.fields List.In];tauto))
   (A.lane_reference_connection view 1323%num 8159%num 1 ltac:(apply B.pending;cbn[B.statements List.In];tauto)ltac:(apply B.field_type;cbn[B.fields List.In];tauto))
   (A.lane_reference_connection view 8159%num 8609%num 1 ltac:(apply B.pending;cbn[B.statements List.In];tauto)ltac:(apply B.field_type;cbn[B.fields List.In];tauto))!Fit.fit_idempotent. reflexivity. }
 rewrite Route Gate in Redirect.
 destruct raw;case Active:(T.active(A.lane_store view)7921%num)in Redirect;try discriminate Redirect;exact Raw.
Qed.
Theorem actual_nonbru_target choices p0 p1 older i0 s0 i1 s1
 (ex:V.edge_view choices p0 older i0 s0)(wb:V.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 8256%num(A.lane_store ex))=false ->
 Store.acc 46584%num(A.lane_store wb)=[::true] ->
 Store.acc 41764%num(A.lane_store ex)=[::false] ->
 Store.acc 45566%num(A.lane_store ex)=[::false] ->
 Store.acc 46586%num(A.lane_store wb)=low 39(LoFirrtl.addB_ext(low 39(Store.acc 7919%num(A.lane_store wb)))(from_nat 3 4)).
Proof.
 move=>Capture Redirect CSRZero ALUZero.
 have Raw:=actual_redirect_raw wb Redirect.
 have Carry:=A.lane_current_carry wb 7556%num 1 1298%num WBRedirectBindings.WBRedirectBindings.redirect_decl_prefix WBRedirectBindings.WBRedirectBindings.redirect_decl_suffix(V.view_state ex)(V.view_root ex)WBRedirectBindings.WBRedirectBindings.redirect_decl_split WBRedirectBindings.WBRedirectBindings.redirect_decl_after WBRedirectBindings.WBRedirectBindings.redirect_pending_frame.
 have Next:=WBRedirectCapture.WBRedirectCapture.capture_redirect ex Capture.
 have T7915:=WBRedirectCapture.WBRedirectCapture.control_type wb 7915%num 1 ltac:(cbn[WBRedirectBindings.WBRedirectBindings.control_frontier List.In];tauto).
 have Output:=A.lane_reference_connection wb 7915%num 7556%num 1 ltac:(apply WBRedirectBindings.WBRedirectBindings.control_equation_pending;cbn[WBRedirectBindings.WBRedirectBindings.control_equation_statements List.In];tauto)T7915.
 have[mou[csr[alu[Mou[CSR[ALU Priority]]]]]]:=IMBRUNoRedirectControl.IMBRUNoRedirectControl.redirect_priority_bits ex.
 have MouTrue:Store.acc 41765%num(A.lane_store ex)=[::true].
 { rewrite Output Carry Next Priority in Raw. rewrite CSRZero in CSR. rewrite ALUZero in ALU.
   inversion CSR;subst csr. inversion ALU;subst alu. destruct mou;[exact Mou|discriminate Raw]. }
 have PCEx:=A.lane_reference_connection ex 8316%num 8007%num 39 ltac:(apply PC.pending;cbn[PC.statements List.In];tauto)ltac:(apply PC.field_type;cbn[PC.fields List.In];tauto).
 have PCWB:=A.lane_reference_connection wb 7919%num 7564%num 39 ltac:(apply PC.pending;cbn[PC.statements List.In];tauto)ltac:(apply PC.field_type;cbn[PC.fields List.In];tauto).
 rewrite PCWB(WBUPCContract.WBUPCContract.wbu_pc_two_views choices p0 p1 older i0 s0 i1 s1 ex wb Capture)PCEx !Fit.fit_idempotent Fit.fit_uint_low(low_low _(leqnn 39)).
 rewrite(JumpRedirectTargetTransport.JumpRedirectTargetTransport.captured_target_to_ifu choices p0 p1 older i0 s0 i1 s1 ex wb)Capture(JumpRedirectTargetTransport.JumpRedirectTargetTransport.actual_ex_priority ex)MouTrue.
 change(C.fit(Fuint 39)(C.fit(Fuint 39)(Store.acc 41779%num(A.lane_store ex)))=low 39(LoFirrtl.addB_ext(low 39(Store.acc 8007%num(A.lane_store ex)))(from_nat 3 4))).
 by rewrite Fit.fit_idempotent(MOURedirectTarget.MOURedirectTarget.actual_plus4 ex)Fit.fit_uint_low(low_low _(leqnn 39)).
Qed.
End IMNonBRURedirectTarget.
Print Assumptions IMNonBRURedirectTarget.actual_nonbru_target.
