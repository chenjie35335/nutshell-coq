From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts ReferenceImmediateMuxSemantics ImmediatePayloadNodeSemantics NutCoreModel FrontendBranchIndexBindings DUTIssueInstructionHold ParameterizedRFTransitionCone.
Module FrontendBranchIndexTransport.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Ltac typed actual_view:=apply(NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.field_type actual_view);cbn[NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.typed_fields List.In];tauto.
Ltac control_pending:=apply NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.control_equation_pending;cbn[NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.control_equation_statements List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_capture:
 is_zero(Store.acc 47215%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 46244%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 47219%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Enable.
 exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_enabled_capture view 46244%num 4 1344%num 46243%num 47215%num 47219%num
 NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_decl_prefix NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_decl_suffix NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_drive_prefix NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_drive_suffix
 NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_decl_split NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_drive_split NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_reg_member NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_decl_before NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_decl_after NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_drive_after
 ltac:(control_pending)ltac:(typed view)ltac:(typed view)Enable).
Qed.
Theorem actual_hold:
 is_zero(Store.acc 47215%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 46244%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 46244%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Enable.
 exact(DUTIssueInstructionHold.DUTIssueInstructionHold.lane_disabled_hold view 46244%num 4 1344%num 46243%num 47215%num 47219%num
 NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_decl_prefix NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_decl_suffix NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_drive_prefix NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_drive_suffix
 NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_decl_split NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_drive_split NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_reg_member NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_decl_before NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_decl_after NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_drive_after
 ltac:(control_pending)ltac:(typed view)ltac:(typed view)Enable).
Qed.
Lemma reference sink source:
 List.In(@Sfcnct VarOrder.T sink(@Eref VarOrder.T source))NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.route_statements ->
 List.In(sink,Fuint 4)NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.typed_fields ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Member Typ. exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view sink source 4
 (NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.route_pending _ Member)(NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.field_type view _ _ Typ)).
Qed.
Ltac route:=apply reference;cbn[NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.route_statements NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.typed_fields List.In];tauto.
Theorem ibf_output_pc:
 Store.acc 47219%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 51296%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have Eq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,102)51296%num
 (@Emux VarOrder.T(@Eref VarOrder.T 51321%num)(@Econst VarOrder.T(Fuint 1)[::false])(@Econst VarOrder.T(Fuint 1)[::true]))(erefl _)(erefl true).
 have[Typed Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase[::] _ _ 51296%num 51321%num 1[::false][::true](erefl 1)(erefl 1)Eq.
 have Word:Store.acc 51296%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_zero(Store.acc 51321%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))].
 { change(Store.acc 51296%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=(if ~~is_zero(Store.acc 51321%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then[::false]else[::true]))in Value.
   rewrite Value. by case:(is_zero(Store.acc 51321%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))). }
 have[word[Eval Sink]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 47219%num(@Eprim_unop VarOrder.T(Upad 4)(@Eref VarOrder.T 51296%num))
 ltac:(apply NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.route_pending;cbn[NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.route_statements List.In];tauto).
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(@Eprim_unop VarOrder.T(Upad 4)(@Eref VarOrder.T 51296%num))choices phase[::] _ _ _ (erefl true))in Eval.
 have Equal:=Some_inj Eval. rewrite -Equal in Sink.
 change(Store.acc 47219%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(TE.vtyp 47219%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(LoFirrtl.eunop_op(Upad 4)(TE.vtyp 51296%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(Store.acc 51296%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Sink.
 rewrite Typed Word(NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.field_type view 47219%num(Fuint 4)ltac:(cbn[NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.typed_fields List.In];tauto))in Sink.
 rewrite Word. case:(is_zero(Store.acc 51321%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Sink|-*;exact Sink.
Qed.
Theorem decoder_input_pc:
 Store.acc 3354%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 46244%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have C0:Store.acc 46449%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 46244%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))by route.
 have C1:Store.acc 48356%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 46449%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))by route.
 have C2:Store.acc 48470%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 48356%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))by route.
 have C3:Store.acc 46676%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 48470%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))by route.
 have C4:Store.acc 3354%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 46676%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))by route.
 by rewrite C4 C3 C2 C1 C0 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
End Actual.
Theorem actual_two_views choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 46244%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)
 (if is_zero(Store.acc 47215%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then Store.acc 46244%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)
 else Store.acc 47219%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after 46244%num 4 1344%num NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_decl_prefix NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_decl_suffix
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_decl_split NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_decl_after NutProof.FrontendBranchIndexBindings.FrontendBranchIndexBindings.pc_pending_frame.
 rewrite Carry. case Capture:(is_zero(Store.acc 47215%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))).
 - exact(actual_hold before Capture).
 - exact(actual_capture before Capture).
Qed.
Print Assumptions actual_two_views.
Print Assumptions ibf_output_pc.
Print Assumptions decoder_input_pc.
End FrontendBranchIndexTransport.
