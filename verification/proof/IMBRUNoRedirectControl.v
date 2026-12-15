From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts OriginalX0Assertion.
From NutProof Require FetchRedirectLiveWBTypes ReferenceRFActiveEffectBindings WBRedirectCapture DUTTrapRedirect JumpRedirectTargetBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone ALUPredictionAgreement EffectiveWriteIntent ReferenceImmediateMuxSemantics.
Module IMBRUNoRedirectControl.
Module RedirectLocalBindings.
Definition fields:seq(VarOrder.T*fgtyp):=[::(46584%num,Fuint 1);(1324%num,Fuint 1);(1323%num,Fuint 1);(8159%num,Fuint 1);(8609%num,Fuint 1);(7915%num,Fuint 1);(7921%num,Fuint 1)].
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_15582;lo_module_0_stmt_64544;lo_module_0_stmt_56334;lo_module_0_stmt_55869;lo_module_0_stmt_55739;lo_module_0_stmt_56561].
Definition positions:seq(nat*nat):=[::(121,94);(504,32);(440,14);(436,61);(435,59);(441,113)].
Lemma actual_rows:map ReferenceAddPathTypeMembers.reference_type_position_statement positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_positions:all ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filters:all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st:List.In st statements->List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -actual_rows in Member. apply List.in_map_iff in Member as[pos[Equal In]]. subst st.
   exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member pos(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ valid_positions In)).
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filters Member).
Qed.
Lemma field_type{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)fields->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof. exact(FetchRedirectLiveWBTypes.FetchRedirectLiveWBTypes.field_type view id typ). Qed.
Print Assumptions pending.
Print Assumptions field_type.
End RedirectLocalBindings.

Module RedirectTargetLocalTransport.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply JumpRedirectTargetBindings.JumpRedirectTargetBindings.pending;cbn[JumpRedirectTargetBindings.JumpRedirectTargetBindings.statements List.In];tauto.
Ltac field:=apply JumpRedirectTargetBindings.JumpRedirectTargetBindings.field_type;cbn[JumpRedirectTargetBindings.JumpRedirectTargetBindings.fields List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma mux39 sink guard left right:
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T left)(@Eref VarOrder.T right)))(LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp left(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39 ->TE.vtyp right(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39 ->
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 39)
 (if is_zero(Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc right(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc left(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Pending TL TR.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ sink _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ Pending)(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite TL TR maxnn Nat.max_id !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref subnn !zext0 in Value.
 case:(is_zero(Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma alias sink source:
 List.In(@Sfcnct VarOrder.T sink(@Eref VarOrder.T source))JumpRedirectTargetBindings.JumpRedirectTargetBindings.statements ->
 List.In(sink,Fuint 39)JumpRedirectTargetBindings.JumpRedirectTargetBindings.fields ->
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc source(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Member Typed. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view sink source 39(JumpRedirectTargetBindings.JumpRedirectTargetBindings.pending _ Member)(JumpRedirectTargetBindings.JumpRedirectTargetBindings.field_type view _ _ Typed)). Qed.
Theorem actual_ex_priority:
 Store.acc 41701%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 39)
 (if is_zero(Store.acc 41765%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then
 LoCircuit.LoCircuit.fit(Fuint 39)(if is_zero(Store.acc 41764%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 41782%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 41783%num(ActualRegisterLane.ActualRegisterLane.lane_store view))
 else Store.acc 41779%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have First:=mux39 41778%num 41764%num 41783%num 41782%num ltac:(member)ltac:(field)ltac:(field).
 have Last:=mux39 41701%num 41765%num 41779%num 41778%num ltac:(member)ltac:(field)ltac:(field).
 by rewrite Last First.
Qed.
Theorem actual_wb_next:
 Store.acc 7560%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit(Fuint 39)
 (if is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 7560%num(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 41701%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[word[Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view 7560%num 39 1298%num JumpRedirectTargetBindings.JumpRedirectTargetBindings.decl_prefix JumpRedirectTargetBindings.JumpRedirectTargetBindings.decl_suffix JumpRedirectTargetBindings.JumpRedirectTargetBindings.drive_prefix JumpRedirectTargetBindings.JumpRedirectTargetBindings.drive_suffix(@Eref VarOrder.T 7559%num)JumpRedirectTargetBindings.JumpRedirectTargetBindings.decl_split JumpRedirectTargetBindings.JumpRedirectTargetBindings.drive_split JumpRedirectTargetBindings.JumpRedirectTargetBindings.is_reg JumpRedirectTargetBindings.JumpRedirectTargetBindings.decl_before JumpRedirectTargetBindings.JumpRedirectTargetBindings.decl_after JumpRedirectTargetBindings.JumpRedirectTargetBindings.drive_after.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value (@Eref VarOrder.T 7559%num)choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 7560%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Logic.eq_refl)in Value.
 injection Value as Word. rewrite -Word in Next.
 have Select:=mux39 7559%num 8256%num 8314%num 7560%num ltac:(member)ltac:(field)ltac:(field).
 have Source:=alias 8314%num 41701%num ltac:(cbn[JumpRedirectTargetBindings.JumpRedirectTargetBindings.statements List.In];tauto)ltac:(cbn[JumpRedirectTargetBindings.JumpRedirectTargetBindings.fields List.In];tauto).
 change(Store.acc 7560%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 7559%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next.
 rewrite Next Select ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent Source.
 case:(is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent 39 _).
Qed.
Theorem actual_wb_to_ifu:
 Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 7560%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(alias 46586%num 1328%num ltac:(cbn[JumpRedirectTargetBindings.JumpRedirectTargetBindings.statements List.In];tauto)ltac:(cbn[JumpRedirectTargetBindings.JumpRedirectTargetBindings.fields List.In];tauto))
 (alias 1328%num 1327%num ltac:(cbn[JumpRedirectTargetBindings.JumpRedirectTargetBindings.statements List.In];tauto)ltac:(cbn[JumpRedirectTargetBindings.JumpRedirectTargetBindings.fields List.In];tauto))
 (alias 1327%num 8161%num ltac:(cbn[JumpRedirectTargetBindings.JumpRedirectTargetBindings.statements List.In];tauto)ltac:(cbn[JumpRedirectTargetBindings.JumpRedirectTargetBindings.fields List.In];tauto))
 (alias 8161%num 7917%num ltac:(cbn[JumpRedirectTargetBindings.JumpRedirectTargetBindings.statements List.In];tauto)ltac:(cbn[JumpRedirectTargetBindings.JumpRedirectTargetBindings.fields List.In];tauto))
 (alias 7917%num 7560%num ltac:(cbn[JumpRedirectTargetBindings.JumpRedirectTargetBindings.statements List.In];tauto)ltac:(cbn[JumpRedirectTargetBindings.JumpRedirectTargetBindings.fields List.In];tauto))!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 reflexivity.
Qed.
End Actual.
Theorem captured_target_to_ifu choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=LoCircuit.LoCircuit.fit(Fuint 39)
 (if is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store before))then Store.acc 7560%num(ActualRegisterLane.ActualRegisterLane.lane_store before)else Store.acc 41701%num(ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry after 7560%num 39 1298%num JumpRedirectTargetBindings.JumpRedirectTargetBindings.decl_prefix JumpRedirectTargetBindings.JumpRedirectTargetBindings.decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(ActualFlatEdgeView.ActualFlatEdgeView.view_root before)JumpRedirectTargetBindings.JumpRedirectTargetBindings.decl_split JumpRedirectTargetBindings.JumpRedirectTargetBindings.decl_after JumpRedirectTargetBindings.JumpRedirectTargetBindings.pending_frame.
 by rewrite(actual_wb_to_ifu after)Carry(actual_wb_next before)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.

Print Assumptions mux39.
Print Assumptions alias.
Print Assumptions actual_ex_priority.
Print Assumptions actual_wb_next.
Print Assumptions actual_wb_to_ifu.
Print Assumptions captured_target_to_ifu.
End RedirectTargetLocalTransport.





Module T.
Definition active (s:Store.t) (id:VarOrder.T) := ~~ is_zero (Store.acc id s).
Lemma wb_valid_boolean {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (7921%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) =
 [::active (ActualRegisterLane.ActualRegisterLane.lane_store view) (7921%num)].
Proof.
 have Observed : Store.acc (7921%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) =
   LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (7568%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply NutProof.WBUControlFields.WBUControlFields.control_reference;
   [cbn [NutProof.WBUControlBindings.WBUControlBindings.control_equation_statements List.In]; tauto |
    cbn [NutProof.WBUControlBindings.WBUControlBindings.control_frontier List.In]; tauto]. }
 have Width : size (Store.acc (7921%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1.
 { by rewrite Observed ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 have [bit Bit] := EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width.
 unfold active. rewrite Bit. by destruct bit.
Qed.
End T.






Lemma alu_redirect_port_filter : x0_pending_filter (@Sfcnct VarOrder.T 41762%num (@Eref VarOrder.T 45566%num))=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma alu_redirect_port_pending : List.In (@Sfcnct VarOrder.T 41762%num (@Eref VarOrder.T 45566%num)) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - exact (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member (135,72) (erefl true)).
 - exact alu_redirect_port_filter.
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply RedirectLocalBindings.pending;cbn[RedirectLocalBindings.statements List.In];tauto.
Ltac typ:=apply RedirectLocalBindings.field_type;cbn[RedirectLocalBindings.fields List.In];tauto.
Lemma active_wb_no_redirect {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 T.active(ActualRegisterLane.ActualRegisterLane.lane_store view)7921%num=true ->Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 7915%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Active NoRedirect.
 have[raw Raw]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 7915%num 7556%num ltac:(member)ltac:(typ).
 have Gate:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 8609%num 7915%num 7921%num raw(T.active(ActualRegisterLane.ActualRegisterLane.lane_store view)7921%num)ltac:(member)ltac:(typ)ltac:(typ)Raw(T.wb_valid_boolean view).
 have Route:Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8609%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46584%num 1324%num 1 ltac:(member)ltac:(typ))
 (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1324%num 1323%num 1 ltac:(member)ltac:(typ))
 (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1323%num 8159%num 1 ltac:(member)ltac:(typ))
 (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8159%num 8609%num 1 ltac:(member)ltac:(typ))!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity. }
 rewrite Route Gate Active in NoRedirect. destruct raw;first discriminate NoRedirect. exact Raw.
Qed.
Ltac trapmember:=apply DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_pending;cbn[DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_statements List.In];tauto.
Lemma redirect_priority_bits {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 exists mou csr alu,
 Store.acc 41765%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::mou] /\Store.acc 41764%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::csr] /\
 Store.acc 45566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::alu] /\Store.acc 41699%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::mou||csr||alu].
Proof.
 have[mou Mou]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 41765%num 41418%num ltac:(trapmember)(DUTTrapRedirect.DUTTrapRedirect.bit_type view 41765%num(erefl true)).
 have[csr CSR]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 41764%num 42044%num ltac:(trapmember)(DUTTrapRedirect.DUTTrapRedirect.bit_type view 41764%num(erefl true)).
 have Equation:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(133,100)45566%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 45756%num)(@Eref VarOrder.T 45575%num))(erefl _)(erefl true).
 have Ty:= proj1 Equation. cbn[LoFirrtl.type_of_fexpr]in Ty.
 rewrite(ALUPredictionAgreement.ALUPredictionAgreement.field_type view 45756%num(Fuint 1)ltac:(cbn[ALUPredictionAgreement.ALUPredictionAgreement.fields List.In];tauto))(ALUPredictionAgreement.ALUPredictionAgreement.field_type view 45575%num(Fuint 1)ltac:(cbn[ALUPredictionAgreement.ALUPredictionAgreement.fields List.In];tauto))in Ty.
 have[alu ALU]:=ALUPredictionAgreement.ALUPredictionAgreement.bit view 45566%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 45756%num)(@Eref VarOrder.T 45575%num))(133,100)(erefl _)(erefl true)Ty.
 have Port:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41762%num 45566%num 1 alu_redirect_port_pending(DUTTrapRedirect.DUTTrapRedirect.bit_type view 41762%num(erefl true)).
 have[_ Inner]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41775%num(@Emux VarOrder.T(@Eref VarOrder.T 41764%num)(@Eref VarOrder.T 41764%num)(@Eref VarOrder.T 41762%num))ltac:(trapmember))(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Inner. cbn[LoFirrtl.type_of_fexpr]in Inner.
 rewrite(DUTTrapRedirect.DUTTrapRedirect.bit_type view 41764%num(erefl true))(DUTTrapRedirect.DUTTrapRedirect.bit_type view 41762%num(erefl true))!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref CSR Port ALU in Inner.
 have[_ Outer]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41699%num(@Emux VarOrder.T(@Eref VarOrder.T 41765%num)(@Eref VarOrder.T 41765%num)(@Eref VarOrder.T 41775%num))ltac:(trapmember))(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Outer. cbn[LoFirrtl.type_of_fexpr]in Outer.
 rewrite(DUTTrapRedirect.DUTTrapRedirect.bit_type view 41765%num(erefl true))(DUTTrapRedirect.DUTTrapRedirect.bit_type view 41775%num(erefl true))!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Mou Inner in Outer.
 exists mou,csr,alu. split;first exact Mou. split;first exact CSR. split;first exact ALU.
 destruct mou,csr,alu;exact Outer.
Qed.
Theorem captured_no_redirect choices p0 p1 older i0 s0 i1 s1
 (ex:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(wb:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store ex))=false ->
 T.active(ActualRegisterLane.ActualRegisterLane.lane_store wb)7921%num=true ->Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)=[::false] ->
 Store.acc 45566%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)=[::false] /\
 Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)=low 39(Store.acc 41782%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)).
Proof.
 move=>Capture Active NoRedirect.
 have Raw:=active_wb_no_redirect wb Active NoRedirect.
 have[mou[csr[alu[Mou[CSR[ALU Redirect]]]]]]:=redirect_priority_bits ex.
 have Bits:mou=false /\csr=false /\alu=false.
 { destruct mou,csr,alu;try(solve[have Bad:=WBRedirectCapture.WBRedirectCapture.captured_redirect choices p0 p1 older i0 s0 i1 s1 ex wb Capture Redirect;rewrite Raw in Bad;discriminate Bad]). repeat split;reflexivity. }
 destruct Bits as[-> [-> ->]]. split;first exact ALU.
 rewrite(RedirectTargetLocalTransport.captured_target_to_ifu choices p0 p1 older i0 s0 i1 s1 ex wb)Capture
 (RedirectTargetLocalTransport.actual_ex_priority ex)Mou CSR.
 change(LoCircuit.LoCircuit.fit(Fuint 39)(LoCircuit.LoCircuit.fit(Fuint 39)(LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 41782%num(ActualRegisterLane.ActualRegisterLane.lane_store ex))))=low 39(Store.acc 41782%num(ActualRegisterLane.ActualRegisterLane.lane_store ex))).
 by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
Qed.
Print Assumptions alu_redirect_port_filter.
Print Assumptions alu_redirect_port_pending.
Print Assumptions active_wb_no_redirect.
Print Assumptions redirect_priority_bits.
Print Assumptions captured_no_redirect.
End IMBRUNoRedirectControl.
