From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts OriginalX0Assertion.
From NutProof Require FetchRedirectLiveWBOwner WBRedirectCapture DUTTrapRedirect JumpRedirectTargetTransport ALUPredictionAgreement EffectiveWriteIntent ReferenceImmediateMuxSemantics.
Module IMBRUNoRedirectControl.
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
Lemma alu_redirect_port_filter : x0_pending_filter (@Sfcnct VarOrder.T 41762%num (@Eref VarOrder.T 45566%num))=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids.
Lemma alu_redirect_port_pending : List.In (@Sfcnct VarOrder.T 41762%num (@Eref VarOrder.T 45566%num)) (C.pending lo_module_0_stmts).
Proof.
 unfold C.pending. apply List.filter_In. split.
 - exact (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member (135,72) (erefl true)).
 - exact alu_redirect_port_filter.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Ltac typ:=apply B.field_type;cbn[B.fields List.In];tauto.
Lemma active_wb_no_redirect {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 T.active(A.lane_store view)7921%num=true ->Store.acc 46584%num(A.lane_store view)=[::false] ->
 Store.acc 7915%num(A.lane_store view)=[::false].
Proof.
 move=>Active NoRedirect.
 have[raw Raw]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 7915%num 7556%num ltac:(member)ltac:(typ).
 have Gate:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 8609%num 7915%num 7921%num raw(T.active(A.lane_store view)7921%num)ltac:(member)ltac:(typ)ltac:(typ)Raw(T.wb_valid_boolean view).
 have Route:Store.acc 46584%num(A.lane_store view)=C.fit(Fuint 1)(Store.acc 8609%num(A.lane_store view)).
 { rewrite(A.lane_reference_connection view 46584%num 1324%num 1 ltac:(member)ltac:(typ))
 (A.lane_reference_connection view 1324%num 1323%num 1 ltac:(member)ltac:(typ))
 (A.lane_reference_connection view 1323%num 8159%num 1 ltac:(member)ltac:(typ))
 (A.lane_reference_connection view 8159%num 8609%num 1 ltac:(member)ltac:(typ))!Fit.fit_idempotent. reflexivity. }
 rewrite Route Gate Active in NoRedirect. destruct raw;first discriminate NoRedirect. exact Raw.
Qed.
Ltac trapmember:=apply TB.control_equation_pending;cbn[TB.control_equation_statements List.In];tauto.
Lemma redirect_priority_bits {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 exists mou csr alu,
 Store.acc 41765%num(A.lane_store view)=[::mou] /\Store.acc 41764%num(A.lane_store view)=[::csr] /\
 Store.acc 45566%num(A.lane_store view)=[::alu] /\Store.acc 41699%num(A.lane_store view)=[::mou||csr||alu].
Proof.
 have[mou Mou]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 41765%num 41418%num ltac:(trapmember)(Trap.bit_type view 41765%num(erefl true)).
 have[csr CSR]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 41764%num 42044%num ltac:(trapmember)(Trap.bit_type view 41764%num(erefl true)).
 have Equation:=M.equation view(133,100)45566%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 45756%num)(@Eref VarOrder.T 45575%num))(erefl _)(erefl true).
 have Ty:= proj1 Equation. cbn[LoFirrtl.type_of_fexpr]in Ty.
 rewrite(AP.field_type view 45756%num(Fuint 1)ltac:(cbn[AP.fields List.In];tauto))(AP.field_type view 45575%num(Fuint 1)ltac:(cbn[AP.fields List.In];tauto))in Ty.
 have[alu ALU]:=AP.bit view 45566%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 45756%num)(@Eref VarOrder.T 45575%num))(133,100)(erefl _)(erefl true)Ty.
 have Port:=A.lane_reference_connection view 41762%num 45566%num 1 alu_redirect_port_pending(Trap.bit_type view 41762%num(erefl true)).
 have[_ Inner]:=Fit.node_legacy _ _ _ _ _ _ _(V.view_nodes view 41775%num(@Emux VarOrder.T(@Eref VarOrder.T 41764%num)(@Eref VarOrder.T 41764%num)(@Eref VarOrder.T 41762%num))ltac:(trapmember))(erefl true).
 rewrite Fit.value_mux in Inner. cbn[LoFirrtl.type_of_fexpr]in Inner.
 rewrite(Trap.bit_type view 41764%num(erefl true))(Trap.bit_type view 41762%num(erefl true))!Fit.value_ref CSR Port ALU in Inner.
 have[_ Outer]:=Fit.node_legacy _ _ _ _ _ _ _(V.view_nodes view 41699%num(@Emux VarOrder.T(@Eref VarOrder.T 41765%num)(@Eref VarOrder.T 41765%num)(@Eref VarOrder.T 41775%num))ltac:(trapmember))(erefl true).
 rewrite Fit.value_mux in Outer. cbn[LoFirrtl.type_of_fexpr]in Outer.
 rewrite(Trap.bit_type view 41765%num(erefl true))(Trap.bit_type view 41775%num(erefl true))!Fit.value_ref Mou Inner in Outer.
 exists mou,csr,alu. split;first exact Mou. split;first exact CSR. split;first exact ALU.
 destruct mou,csr,alu;exact Outer.
Qed.
Theorem captured_no_redirect choices p0 p1 older i0 s0 i1 s1
 (ex:V.edge_view choices p0 older i0 s0)(wb:V.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 8256%num(A.lane_store ex))=false ->
 T.active(A.lane_store wb)7921%num=true ->Store.acc 46584%num(A.lane_store wb)=[::false] ->
 Store.acc 45566%num(A.lane_store ex)=[::false] /\
 Store.acc 46586%num(A.lane_store wb)=low 39(Store.acc 41782%num(A.lane_store ex)).
Proof.
 move=>Capture Active NoRedirect.
 have Raw:=active_wb_no_redirect wb Active NoRedirect.
 have[mou[csr[alu[Mou[CSR[ALU Redirect]]]]]]:=redirect_priority_bits ex.
 have Bits:mou=false /\csr=false /\alu=false.
 { destruct mou,csr,alu;try(solve[have Bad:=WBRedirectCapture.WBRedirectCapture.captured_redirect choices p0 p1 older i0 s0 i1 s1 ex wb Capture Redirect;rewrite Raw in Bad;discriminate Bad]). repeat split;reflexivity. }
 destruct Bits as[-> [-> ->]]. split;first exact ALU.
 rewrite(JumpRedirectTargetTransport.JumpRedirectTargetTransport.captured_target_to_ifu choices p0 p1 older i0 s0 i1 s1 ex wb)Capture
 (JumpRedirectTargetTransport.JumpRedirectTargetTransport.actual_ex_priority ex)Mou CSR.
 change(C.fit(Fuint 39)(C.fit(Fuint 39)(C.fit(Fuint 39)(Store.acc 41782%num(A.lane_store ex))))=low 39(Store.acc 41782%num(A.lane_store ex))).
 by rewrite !Fit.fit_idempotent Fit.fit_uint_low.
Qed.
End IMBRUNoRedirectControl.
