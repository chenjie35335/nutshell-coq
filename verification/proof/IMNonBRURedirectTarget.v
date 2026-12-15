From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts OriginalX0Assertion.
From NutProof Require WBRedirectCapture DUTTrapRedirect ALUPredictionAgreement EffectiveWriteIntent ReferenceImmediateMuxSemantics.
From NutProof Require MOURedirectTarget MOUWritebackPCBindings WBUPCContract IMBRUNoRedirectControl.
Module IMNonBRURedirectTarget.











Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_redirect_raw{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc 7915%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Redirect.
 have[raw Raw]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 7915%num 7556%num ltac:(apply IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.pending;cbn[IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.statements List.In];tauto)ltac:(apply IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.field_type;cbn[IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.fields List.In];tauto).
 have Gate:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 8609%num 7915%num 7921%num raw(IMBRUNoRedirectControl.IMBRUNoRedirectControl.T.active(ActualRegisterLane.ActualRegisterLane.lane_store view)7921%num)ltac:(apply IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.pending;cbn[IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.statements List.In];tauto)ltac:(apply IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.field_type;cbn[IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.fields List.In];tauto)ltac:(apply IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.field_type;cbn[IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.fields List.In];tauto)Raw(IMBRUNoRedirectControl.IMBRUNoRedirectControl.T.wb_valid_boolean view).
 have Route:Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8609%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46584%num 1324%num 1 ltac:(apply IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.pending;cbn[IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.statements List.In];tauto)ltac:(apply IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.field_type;cbn[IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.fields List.In];tauto))
   (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1324%num 1323%num 1 ltac:(apply IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.pending;cbn[IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.statements List.In];tauto)ltac:(apply IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.field_type;cbn[IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.fields List.In];tauto))
   (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1323%num 8159%num 1 ltac:(apply IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.pending;cbn[IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.statements List.In];tauto)ltac:(apply IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.field_type;cbn[IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.fields List.In];tauto))
   (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8159%num 8609%num 1 ltac:(apply IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.pending;cbn[IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.statements List.In];tauto)ltac:(apply IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.field_type;cbn[IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectLocalBindings.fields List.In];tauto))!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity. }
 rewrite Route Gate in Redirect.
 destruct raw;case Active:(IMBRUNoRedirectControl.IMBRUNoRedirectControl.T.active(ActualRegisterLane.ActualRegisterLane.lane_store view)7921%num)in Redirect;try discriminate Redirect;exact Raw.
Qed.
Theorem actual_nonbru_target choices p0 p1 older i0 s0 i1 s1
 (ex:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(wb:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store ex))=false ->
 Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)=[::true] ->
 Store.acc 41764%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)=[::false] ->
 Store.acc 45566%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)=[::false] ->
 Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)=low 39(LoFirrtl.addB_ext(low 39(Store.acc 7919%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)))(from_nat 3 4)).
Proof.
 move=>Capture Redirect CSRZero ALUZero.
 have Raw:=actual_redirect_raw wb Redirect.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry wb 7556%num 1 1298%num WBRedirectBindings.WBRedirectBindings.redirect_decl_prefix WBRedirectBindings.WBRedirectBindings.redirect_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex)WBRedirectBindings.WBRedirectBindings.redirect_decl_split WBRedirectBindings.WBRedirectBindings.redirect_decl_after WBRedirectBindings.WBRedirectBindings.redirect_pending_frame.
 have Next:=WBRedirectCapture.WBRedirectCapture.capture_redirect ex Capture.
 have T7915:=WBRedirectCapture.WBRedirectCapture.control_type wb 7915%num 1 ltac:(cbn[WBRedirectBindings.WBRedirectBindings.control_frontier List.In];tauto).
 have Output:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection wb 7915%num 7556%num 1 ltac:(apply WBRedirectBindings.WBRedirectBindings.control_equation_pending;cbn[WBRedirectBindings.WBRedirectBindings.control_equation_statements List.In];tauto)T7915.
 have[mou[csr[alu[Mou[CSR[ALU Priority]]]]]]:=IMBRUNoRedirectControl.IMBRUNoRedirectControl.redirect_priority_bits ex.
 have MouTrue:Store.acc 41765%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)=[::true].
 { rewrite Output Carry Next Priority in Raw. rewrite CSRZero in CSR. rewrite ALUZero in ALU.
   inversion CSR;subst csr. inversion ALU;subst alu. destruct mou;[exact Mou|discriminate Raw]. }
 have PCEx:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection ex 8316%num 8007%num 39 ltac:(apply MOUWritebackPCBindings.MOUWritebackPCBindings.pending;cbn[MOUWritebackPCBindings.MOUWritebackPCBindings.statements List.In];tauto)ltac:(apply MOUWritebackPCBindings.MOUWritebackPCBindings.field_type;cbn[MOUWritebackPCBindings.MOUWritebackPCBindings.fields List.In];tauto).
 have PCWB:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection wb 7919%num 7564%num 39 ltac:(apply MOUWritebackPCBindings.MOUWritebackPCBindings.pending;cbn[MOUWritebackPCBindings.MOUWritebackPCBindings.statements List.In];tauto)ltac:(apply MOUWritebackPCBindings.MOUWritebackPCBindings.field_type;cbn[MOUWritebackPCBindings.MOUWritebackPCBindings.fields List.In];tauto).
 rewrite PCWB(WBUPCContract.WBUPCContract.wbu_pc_two_views choices p0 p1 older i0 s0 i1 s1 ex wb Capture)PCEx !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(leqnn 39)).
 rewrite(IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectTargetLocalTransport.captured_target_to_ifu choices p0 p1 older i0 s0 i1 s1 ex wb)Capture(IMBRUNoRedirectControl.IMBRUNoRedirectControl.RedirectTargetLocalTransport.actual_ex_priority ex)MouTrue.
 change(LoCircuit.LoCircuit.fit(Fuint 39)(LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 41779%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)))=low 39(LoFirrtl.addB_ext(low 39(Store.acc 8007%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)))(from_nat 3 4))).
 by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(MOURedirectTarget.MOURedirectTarget.actual_plus4 ex)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(leqnn 39)).
Qed.
End IMNonBRURedirectTarget.
Print Assumptions IMNonBRURedirectTarget.actual_nonbru_target.
