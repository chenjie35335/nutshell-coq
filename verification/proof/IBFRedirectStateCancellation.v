From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTIBFIdleTransition DUTIBFIdleSelection DUTIBFAlignedWords DUTIBFControlFields DUTIBFStateBindings DUTIBFStateInitialization TypeFlowCertificates ReferenceImmediateMuxSemantics IBFHalfwordPCContract FetchRedirectCancellation ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module IBFRedirectStateCancellation.







Definition frontier:seq(VarOrder.T*fgtyp):=[::(51294%num,Fuint 2);(51406%num,Fuint 3);(51324%num,Fuint 1);(46500%num,Fuint 4);(46570%num,Fuint 1);(46226%num,Fuint 1);(46490%num,Fuint 1);(46488%num,Fuint 1)].
Definition targets:seq VarOrder.T:=[::51339%num;51293%num].
Lemma certificate:TypeFlowCertificates.check_type_targets targets(Fuint 2)
 (TypeFlowCertificates.propagate_node_types NutProof.DUTIBFIdleTransition.DUTIBFIdleTransition.nodes(TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma control_type id:List.In id targets ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof.
 move=>Member.
 have EncodingType:=proj1(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))(erefl _)(erefl true)).
 change(TE.vtyp 51324%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in EncodingType.
 have Front:TypeFlowCertificates.frontier_type_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)frontier.
 { unfold TypeFlowCertificates.frontier_type_facts,frontier.
   constructor;first exact(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view).
   constructor;first exact(DUTIBFAlignedWords.DUTIBFAlignedWords.field_type view 51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto)).
   constructor;first exact EncodingType.
   constructor;first by apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto.
   constructor;first by apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto.
   constructor;first by apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto.
   constructor;first by apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto.
   constructor;first by apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto.
   constructor. }
 have Types:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)NutProof.DUTIBFIdleTransition.DUTIBFIdleTransition.nodes(NutProof.DUTIBFIdleTransition.DUTIBFIdleTransition.equations view).
 exact(TypeFlowCertificates.checked_type_targets_sound frontier NutProof.DUTIBFIdleTransition.DUTIBFIdleTransition.nodes targets(Fuint 2) _ Front Types certificate id Member).
Qed.
Theorem masked_next_idle:
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc 51294%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 0.
Proof.
 move=>Mask.
 have MT:=DUTIBFControlFields.DUTIBFControlFields.field_type view 46488%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have[_ Guard]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51334%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,100)51334%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 46488%num)(@Econst VarOrder.T(Fuint 1)[::false]))(erefl _)(erefl true))(erefl true).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Guard. cbn[LoFirrtl.type_of_fexpr]in Guard. rewrite MT Mask in Guard.
 change(Store.acc 51334%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Guard.
 have[_ Control]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51293%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,85)51293%num(@Emux VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51339%num)(@Econst VarOrder.T(Fuint 2)[::false;false]))(erefl _)(erefl true))(erefl true).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Control. cbn[LoFirrtl.type_of_fexpr]in Control.
 rewrite(control_type 51339%num ltac:(cbn[targets List.In];tauto)) !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Guard Nat.max_id maxnn subnn !zext0 in Control.
 change(Store.acc 51293%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0)in Control.
 have ControlType:=control_type 51293%num ltac:(cbn[targets List.In];tauto).
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51294%num 2 46572%num NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_suffix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_reg_member NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_before NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_after.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 51294%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true))in Value.
 unfold NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body in Value. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ControlType !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Control in Value.
 change(Some(if ~~is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 2 0 else from_nat 2 0)=Some word)in Value.
 rewrite if_same in Value. inversion Value;subst word. exact Next.
Qed.
Theorem redirect_next_idle:
 is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 51294%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 0.
Proof.
 move=>Redirect. apply masked_next_idle.
 by rewrite(proj2(proj2(FetchRedirectCancellation.FetchRedirectCancellation.actual_flushes view)))Redirect.
Qed.
End Actual.
Theorem after_redirect_uses_input choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false] ->
 Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=low 39(Store.acc 46566%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)).
Proof.
 move=>Redirect Mask.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after 51294%num 2 46572%num NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after DUTIBFStateInitialization.DUTIBFStateInitialization.pending_frame.
 have Idle:Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 0 by rewrite Carry(redirect_next_idle before Redirect).
 exact(IBFHalfwordPCContract.IBFHalfwordPCContract.normal_first_pc after Idle Mask).
Qed.
Print Assumptions masked_next_idle.
Print Assumptions redirect_next_idle.
Print Assumptions after_redirect_uses_input.
End IBFRedirectStateCancellation.
