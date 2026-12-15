From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFExtraWaitingPCSources IBFExtraTwoInverseControl DUTIBFControlFields DUTIBFIdleSelection DUTIBFStateBindings IBFExtraOffsetRegisterStep IBFCarryPCOwnerHistory IBFHalfwordPCContract FetchQueueFields ReferenceImmediateMuxSemantics.
Module IBFExtraNoFireClassification.










Definition candidate store:=if is_zero(Store.acc 51391%num store)then
 (if is_zero(Store.acc 51397%num store)then from_nat 2 1 else from_nat 2 2)else from_nat 2 3.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env firrtl.LoCircuit.LoCircuit.reg_ids TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma extra_flags:Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1 ->
 Store.acc 51345%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\ Store.acc 51363%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>State. split.
 - exact(IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.compare_state view 51345%num 0 1(76,101)Logic.eq_refl Logic.eq_refl State).
 - exact(IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.compare_state view 51363%num 1 1(76,123)Logic.eq_refl Logic.eq_refl State).
Qed.
Lemma mask_flag:Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->Store.acc 51334%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Mask. have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,100)51334%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 46488%num)(@Econst VarOrder.T(Fuint 1)[::false]))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46488%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Mask in Value. exact Value.
Qed.
Theorem actual_control:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1 ->
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=false ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51293%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=candidate(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>State NoFire Mask. have[_[Next[_ Finish]]]:=NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.disabled_updates view NoFire.
 have[Idle Extra]:=extra_flags State.
 rewrite(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51293 view)(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51339 view)Idle(mask_flag Mask)(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51354 view)Extra
 (NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51370 view)(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51395 view)(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51399 view)(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.value_51403 view)Next Finish State.
 unfold candidate. case:(is_zero(Store.acc 51391%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));case:(is_zero(Store.acc 51397%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
Theorem actual_next:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1 ->
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=false ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51294%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then candidate(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else from_nat 2 0.
Proof.
 move=>State NoFire Mask. have Control:=actual_control State NoFire Mask.
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51294%num 2 46572%num NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_suffix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_reg_member NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_before NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_after.
 rewrite(firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody 51294%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Logic.eq_refl)in Value.
 unfold NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body in Value. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.actual_type view 51293%num(Fuint 2)ltac:(cbn[NutProof.IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.fields List.In];tauto))!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Control in Value.
 unfold candidate in Value|-*.
 case:(is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;
 case:(is_zero(Store.acc 51391%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;
 case:(is_zero(Store.acc 51397%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;
 have Same:=Some_inj Value;rewrite Next -Same;reflexivity.
Qed.
Theorem waiting_pcr wait3:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1 ->
 (lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=false ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51294%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2(if wait3 then 3 else 2) ->
 is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=true /\
 Store.acc 51288%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>State NoFire Mask Waiting.
 have Rule:=actual_next State NoFire Mask. rewrite Rule in Waiting.
 have Reset:is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { case Reset:(is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Waiting;first exact Reset. destruct wait3;discriminate Waiting. }
 rewrite Reset /candidate in Waiting.
 have Guard:=mask_flag Mask. have[Idle Extra]:=extra_flags State.
 have Overwrite:NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=true.
 { rewrite /NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite Guard Idle Extra.
   case J:(is_zero(Store.acc 51391%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Waiting|-*;
   case Q:(is_zero(Store.acc 51397%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Waiting|-*;
   destruct wait3;try discriminate Waiting;reflexivity. }
 split;first exact Reset. split;first exact Overwrite.
 by rewrite(NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.actual_next view)Overwrite.
Qed.
End Actual.
Print Assumptions waiting_pcr.
End IBFExtraNoFireClassification.
