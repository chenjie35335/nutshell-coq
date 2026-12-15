From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFCarryHalfwordBindings IBFCarryPCOwnerHistory DUTIBFInputTypes ActualSelectedNodeEquations TypeFlowCertificates ReferenceImmediateMuxSemantics ImmediatePayloadNodeSemantics RFInitializationBase ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module IBFCarryHalfwordOwner.








Definition frontier:seq(VarOrder.T*fgtyp):=[::(51284%num,Fuint 16);(46568%num,Fuint 64)].
Definition targets:seq VarOrder.T:=[::51425%num;51421%num;51398%num;51393%num;51420%num;51349%num;51392%num;51365%num;51348%num;51336%num;51283%num;51284%num].
Lemma certificate:TypeFlowCertificates.check_type_targets targets(Fuint 16)
 (TypeFlowCertificates.propagate_node_types IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.control_equation_statements(TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition value(source:IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.origin):=match source with None=>zeros 16|Some(_,store)=>extract 63 48(Store.acc 46568%num store)end.
Lemma fitted source:LoCircuit.LoCircuit.fit(Fuint 16)(value source)=value source.
Proof.
 apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. destruct source as[[id store]|];cbn[value];[exact(size_extract _ _ _)|exact(size_nseq _ _)].
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac pending:=apply IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.control_equation_pending;cbn[IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.control_equation_statements List.In];tauto.
Lemma type16 id:List.In id targets ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 16.
Proof.
 move=>Member.
 have Front:TypeFlowCertificates.frontier_type_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)frontier.
 { unfold TypeFlowCertificates.frontier_type_facts,frontier.
   constructor;first exact(DUTIBFInputTypes.DUTIBFInputTypes.field_type view 51284%num(Fuint 16)ltac:(cbn[DUTIBFInputTypes.DUTIBFInputTypes.typed_fields List.In];tauto)).
   constructor;first exact(DUTIBFInputTypes.DUTIBFInputTypes.field_type view 46568%num(Fuint 64)ltac:(cbn[DUTIBFInputTypes.DUTIBFInputTypes.typed_fields List.In];tauto)).
   constructor. }
 have Tags:all ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.control_equation_statements=true by reflexivity.
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.control_equation_statements Tags IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.control_equation_pending.
 have Types:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.control_equation_statements Facts.
 exact(TypeFlowCertificates.checked_type_targets_sound frontier IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.control_equation_statements targets(Fuint 16) _ Front Types certificate id Member).
Qed.
Lemma mux16 sink guard left right:
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T left)(@Eref VarOrder.T right)))(LoCircuit.LoCircuit.pending lo_module_0_stmts)->
 TE.vtyp left(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 16 ->TE.vtyp right(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 16 ->
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 16)(if is_zero(Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc right(ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc left(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Pending TL TR.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ sink _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ Pending)(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite TL TR maxnn Nat.max_id !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref subnn !zext0 in Value.
 case:(is_zero(Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Ltac typ16:=apply type16;cbn[targets List.In];tauto.
Theorem actual_next:
 Store.acc 51284%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 16)(if IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(ActualRegisterLane.ActualRegisterLane.lane_store view)then extract 63 48(Store.acc 46568%num(ActualRegisterLane.ActualRegisterLane.lane_store view))else Store.acc 51284%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[word[Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51284%num 16 46572%num IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_decl_prefix IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_decl_suffix IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_drive_prefix IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_drive_suffix IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_driver_body IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_decl_split IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_drive_split IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_reg_member IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_decl_before IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_decl_after IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_drive_after.
 change(Some(Store.acc 51283%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=Some word)in Value.
 have Same:=Some_inj Value. subst word.
 have E0:=mux16 51283%num 51334%num 51336%num 51284%num ltac:(pending)ltac:(typ16)ltac:(typ16).
 have E1:=mux16 51336%num 51345%num 51349%num 51348%num ltac:(pending)ltac:(typ16)ltac:(typ16).
 have E2:=mux16 51349%num 51419%num 51421%num 51420%num ltac:(pending)ltac:(typ16)ltac:(typ16).
 have E3:=mux16 51420%num 51424%num 51425%num 51284%num ltac:(pending)ltac:(typ16)ltac:(typ16).
 have E4:=mux16 51348%num 51363%num 51365%num 51284%num ltac:(pending)ltac:(typ16)ltac:(typ16).
 have E5:=mux16 51365%num 51391%num 51393%num 51392%num ltac:(pending)ltac:(typ16)ltac:(typ16).
 have E6:=mux16 51392%num 51397%num 51398%num 51284%num ltac:(pending)ltac:(typ16)ltac:(typ16).
 have[_ X0]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::] _ _ 51425%num 46568%num 63 48(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,121)51425%num(@Eprim_unop VarOrder.T(Uextr 63 48)(@Eref VarOrder.T 46568%num))(erefl _)(erefl true)).
 have[_ X1]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::] _ _ 51421%num 46568%num 63 48(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,11)51421%num(@Eprim_unop VarOrder.T(Uextr 63 48)(@Eref VarOrder.T 46568%num))(erefl _)(erefl true)).
 have[_ X2]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::] _ _ 51398%num 46568%num 63 48(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,36)51398%num(@Eprim_unop VarOrder.T(Uextr 63 48)(@Eref VarOrder.T 46568%num))(erefl _)(erefl true)).
 have[_ X3]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::] _ _ 51393%num 46568%num 63 48(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,42)51393%num(@Eprim_unop VarOrder.T(Uextr 63 48)(@Eref VarOrder.T 46568%num))(erefl _)(erefl true)).
 rewrite Next E0 E1 E2 E3 E4 E5 E6 X0 X1 X2 X3 /IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite.
 case:(is_zero(Store.acc 51334%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));
 case:(is_zero(Store.acc 51345%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));
 case:(is_zero(Store.acc 51363%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));
 case:(is_zero(Store.acc 51419%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));
 case:(is_zero(Store.acc 51424%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));
 case:(is_zero(Store.acc 51391%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));
 case:(is_zero(Store.acc 51397%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
End Actual.
(* PC and saved instruction halfword use the SAME original capture identity,
   proved over the existing actual PC-owner history, not a separate history. *)
Theorem correspondence choices k states source:IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.history choices k states source ->
 exists root,LoCircuit.LoCircuit.state_at[::]states=Some root /\Store.acc 51284%num(LoCircuit.LoCircuit.next_registers root)=value source.
Proof.
 move=>History. induction History as[inputs states Initialize|k previous inputs states source view History IH].
 - have[root[Root[_ Zero]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts 51284%num 16 46572%num IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_decl_prefix IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_decl_suffix Logic.eq_refl IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_decl_split IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_decl_after IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_pending_frame Initialize.
   exists root. exact(conj Root Zero).
 - have[root[Root Old]]:=IH.
   have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 51284%num 16 46572%num IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_decl_prefix IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_decl_suffix root Root IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_decl_split IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_decl_after IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_pending_frame.
   exists(ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   rewrite(actual_next view). unfold IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.advance. case Enabled:(IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(ActualRegisterLane.ActualRegisterLane.lane_store view)).
   + cbn[value]. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 16 (extract 63 48(Store.acc 46568%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(size_extract 63 48(Store.acc 46568%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))).
   + by rewrite Carry Old fitted.
Qed.
Theorem current_value choices k previous inputs states source(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.history choices k previous source ->Store.acc 51284%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=value source.
Proof.
 move=>History. have[root[Root Old]]:=correspondence choices k previous source History.
 by rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 51284%num 16 46572%num IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_decl_prefix IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_decl_suffix root Root IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_decl_split IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_decl_after IBFCarryHalfwordBindings.IBFCarryHalfwordBindings.pc_pending_frame)Old.
Qed.
Print Assumptions actual_next.
Print Assumptions correspondence.
End IBFCarryHalfwordOwner.
