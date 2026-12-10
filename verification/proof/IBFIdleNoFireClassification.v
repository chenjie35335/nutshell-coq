From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFExtraTwoInverseControl DUTIBFControlFields DUTIBFIdleSelection DUTIBFStateBindings IBFExtraOffsetRegisterStep IBFCarryPCOwnerHistory IBFHalfwordPCContract FetchQueueFields ReferenceImmediateMuxSemantics.
Module IBFIdleNoFireClassification.
Module I:=IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module B:=DUTIBFControlFields.DUTIBFControlFields.
Module ST:=DUTIBFStateBindings.DUTIBFStateBindings.
Module H:=IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.
Definition candidate store:=if is_zero(Store.acc 51419%num store)then
 (if is_zero(Store.acc 51424%num store)then from_nat 2 0 else from_nat 2 2)else from_nat 2 3.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma idle_flag:Store.acc 51294%num(A.lane_store view)=from_nat 2 0 ->Store.acc 51345%num(A.lane_store view)=[::true].
Proof.
 move=>State. have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _
 (M.equation view(76,101)51345%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 2)[::false;false])(@Eref VarOrder.T 51294%num))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary P.value_literal P.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)State in Value. exact Value.
Qed.
Lemma mask_flag:Store.acc 46488%num(A.lane_store view)=[::false] ->Store.acc 51334%num(A.lane_store view)=[::true].
Proof.
 move=>Mask. have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _
 (M.equation view(76,100)51334%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 46488%num)(@Econst VarOrder.T(Fuint 1)[::false]))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary P.value_literal P.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(B.field_type view 46488%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))Mask in Value. exact Value.
Qed.
Theorem actual_control:
 Store.acc 51294%num(A.lane_store view)=from_nat 2 0 ->
 (lsb(Store.acc 46226%num(A.lane_store view))&&lsb(Store.acc 46490%num(A.lane_store view)))=false ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->
 Store.acc 51293%num(A.lane_store view)=candidate(A.lane_store view).
Proof.
 move=>State NoFire Mask. have[Next[_[Finish _]]]:=I.disabled_updates view NoFire.
 rewrite(I.value_51293 view)(I.value_51339 view)(idle_flag State)(mask_flag Mask)
 (I.value_51355 view)(I.value_51423 view)(I.value_51434 view)(I.value_51437 view)Next Finish State.
 unfold candidate. case:(is_zero(Store.acc 51419%num(A.lane_store view)));case:(is_zero(Store.acc 51424%num(A.lane_store view)));reflexivity.
Qed.
Theorem actual_next:
 Store.acc 51294%num(A.lane_store view)=from_nat 2 0 ->
 (lsb(Store.acc 46226%num(A.lane_store view))&&lsb(Store.acc 46490%num(A.lane_store view)))=false ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->
 Store.acc 51294%num(C.next_registers(V.view_state view))=
 if is_zero(Store.acc 46571%num(A.lane_store view))then candidate(A.lane_store view)else from_nat 2 0.
Proof.
 move=>State NoFire Mask. have Control:=actual_control State NoFire Mask.
 have[word[Value Next]]:=A.lane_driver_value view 51294%num 2 46572%num ST.state_decl_prefix ST.state_decl_suffix ST.state_drive_prefix ST.state_drive_suffix ST.state_driver_body ST.state_decl_split ST.state_drive_split ST.state_reg_member ST.state_decl_before ST.state_decl_after ST.state_drive_after.
 rewrite(F.invalid_free_value ST.state_driver_body choices phase[::](F.ConnectionBody 51294%num)(A.lane_store view)(V.view_types view)Logic.eq_refl)in Value.
 unfold ST.state_driver_body in Value. rewrite P.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(I.actual_type view 51293%num(Fuint 2)ltac:(cbn[I.fields List.In];tauto))!P.value_ref P.value_literal Control in Value.
 unfold candidate in Value|-*.
 case:(is_zero(Store.acc 46571%num(A.lane_store view)))in Value|-*;
 case:(is_zero(Store.acc 51419%num(A.lane_store view)))in Value|-*;
 case:(is_zero(Store.acc 51424%num(A.lane_store view)))in Value|-*;
 have Same:=Some_inj Value;rewrite Next -Same;reflexivity.
Qed.
Theorem next_cases:
 Store.acc 51294%num(A.lane_store view)=from_nat 2 0 ->
 (lsb(Store.acc 46226%num(A.lane_store view))&&lsb(Store.acc 46490%num(A.lane_store view)))=false ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->
 Store.acc 51294%num(C.next_registers(V.view_state view))=from_nat 2 0 \/
 Store.acc 51294%num(C.next_registers(V.view_state view))=from_nat 2 2 \/
 Store.acc 51294%num(C.next_registers(V.view_state view))=from_nat 2 3.
Proof.
 move=>State NoFire Mask. rewrite(actual_next State NoFire Mask)/candidate.
 case:(is_zero(Store.acc 46571%num(A.lane_store view)));case:(is_zero(Store.acc 51419%num(A.lane_store view)));case:(is_zero(Store.acc 51424%num(A.lane_store view)));tauto.
Qed.
Theorem waiting_pcr wait3:
 Store.acc 51294%num(A.lane_store view)=from_nat 2 0 ->
 (lsb(Store.acc 46226%num(A.lane_store view))&&lsb(Store.acc 46490%num(A.lane_store view)))=false ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->
 Store.acc 51294%num(C.next_registers(V.view_state view))=from_nat 2(if wait3 then 3 else 2) ->
 is_zero(Store.acc 46571%num(A.lane_store view))=true /\H.overwrite(A.lane_store view)=true /\
 Store.acc 51288%num(C.next_registers(V.view_state view))=Store.acc 46566%num(A.lane_store view).
Proof.
 move=>State NoFire Mask Waiting.
 have Rule:=actual_next State NoFire Mask. rewrite Rule in Waiting.
 have Reset:is_zero(Store.acc 46571%num(A.lane_store view))=true.
 { case Reset:(is_zero(Store.acc 46571%num(A.lane_store view)))in Waiting;first exact Reset. destruct wait3;discriminate Waiting. }
 rewrite Reset /candidate in Waiting.
 have Guard:=mask_flag Mask. have Idle:=idle_flag State.
 have Overwrite:H.overwrite(A.lane_store view)=true.
 { rewrite /H.overwrite Guard Idle.
   case J:(is_zero(Store.acc 51419%num(A.lane_store view)))in Waiting|-*;
   case Q:(is_zero(Store.acc 51424%num(A.lane_store view)))in Waiting|-*;
   destruct wait3;try discriminate Waiting;reflexivity. }
 have PC:=A.lane_reference_connection view 46566%num 46565%num 39
 ltac:(apply(FetchQueueFields.FetchQueueFields.connection_pending 15598 46566%num 46565%num);cbn[FetchQueueFields.FetchQueueFields.connections List.In];tauto)
 ltac:(apply FetchQueueFields.FetchQueueFields.field_type;cbn[FetchQueueFields.FetchQueueFields.typed_fields List.In];tauto).
 have Width:size(Store.acc 46566%num(A.lane_store view))= 39 by rewrite PC P.fit_uint_low size_low.
 split;first exact Reset. split;first exact Overwrite.
 rewrite(H.actual_next view)Overwrite(IBFHalfwordPCContract.IBFHalfwordPCContract.normal_first_pc view State Mask)P.fit_uint_low(low_low _ (leqnn 39)).
 by rewrite -Width low_size.
Qed.
End Actual.
Print Assumptions waiting_pcr.
End IBFIdleNoFireClassification.
