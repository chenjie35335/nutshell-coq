From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel FrontendPCBindings DUTIssueInstructionHold ParameterizedRFTransitionCone.
Module FrontendPCTransport.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Ltac typed actual_view:=apply(NutProof.FrontendPCBindings.FrontendPCBindings.field_type actual_view);cbn[NutProof.FrontendPCBindings.FrontendPCBindings.typed_fields List.In];tauto.
Ltac control_pending:=apply NutProof.FrontendPCBindings.FrontendPCBindings.control_equation_pending;cbn[NutProof.FrontendPCBindings.FrontendPCBindings.control_equation_statements List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_capture:
 is_zero(Store.acc 47215%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 46310%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 47252%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Enable.
 exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_enabled_capture view 46310%num 39 1344%num 46309%num 47215%num 47252%num
 NutProof.FrontendPCBindings.FrontendPCBindings.pc_decl_prefix NutProof.FrontendPCBindings.FrontendPCBindings.pc_decl_suffix NutProof.FrontendPCBindings.FrontendPCBindings.pc_drive_prefix NutProof.FrontendPCBindings.FrontendPCBindings.pc_drive_suffix
 NutProof.FrontendPCBindings.FrontendPCBindings.pc_decl_split NutProof.FrontendPCBindings.FrontendPCBindings.pc_drive_split NutProof.FrontendPCBindings.FrontendPCBindings.pc_reg_member NutProof.FrontendPCBindings.FrontendPCBindings.pc_decl_before NutProof.FrontendPCBindings.FrontendPCBindings.pc_decl_after NutProof.FrontendPCBindings.FrontendPCBindings.pc_drive_after
 ltac:(control_pending)ltac:(typed view)ltac:(typed view)Enable).
Qed.
Theorem actual_hold:
 is_zero(Store.acc 47215%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 46310%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 46310%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Enable.
 exact(DUTIssueInstructionHold.DUTIssueInstructionHold.lane_disabled_hold view 46310%num 39 1344%num 46309%num 47215%num 47252%num
 NutProof.FrontendPCBindings.FrontendPCBindings.pc_decl_prefix NutProof.FrontendPCBindings.FrontendPCBindings.pc_decl_suffix NutProof.FrontendPCBindings.FrontendPCBindings.pc_drive_prefix NutProof.FrontendPCBindings.FrontendPCBindings.pc_drive_suffix
 NutProof.FrontendPCBindings.FrontendPCBindings.pc_decl_split NutProof.FrontendPCBindings.FrontendPCBindings.pc_drive_split NutProof.FrontendPCBindings.FrontendPCBindings.pc_reg_member NutProof.FrontendPCBindings.FrontendPCBindings.pc_decl_before NutProof.FrontendPCBindings.FrontendPCBindings.pc_decl_after NutProof.FrontendPCBindings.FrontendPCBindings.pc_drive_after
 ltac:(control_pending)ltac:(typed view)ltac:(typed view)Enable).
Qed.
Lemma reference sink source:
 List.In(@Sfcnct VarOrder.T sink(@Eref VarOrder.T source))NutProof.FrontendPCBindings.FrontendPCBindings.route_statements ->
 List.In(sink,Fuint 39)NutProof.FrontendPCBindings.FrontendPCBindings.typed_fields ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Member Typ. exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view sink source 39
 (NutProof.FrontendPCBindings.FrontendPCBindings.route_pending _ Member)(NutProof.FrontendPCBindings.FrontendPCBindings.field_type view _ _ Typ)).
Qed.
Ltac route:=apply reference;cbn[NutProof.FrontendPCBindings.FrontendPCBindings.route_statements NutProof.FrontendPCBindings.FrontendPCBindings.typed_fields List.In];tauto.
Theorem ibf_output_pc:
 Store.acc 47252%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. route. Qed.
Theorem decoder_input_pc:
 Store.acc 3387%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 46310%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have C0:Store.acc 46482%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 46310%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))by route.
 have C1:Store.acc 48389%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 46482%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))by route.
 have C2:Store.acc 48503%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 48389%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))by route.
 have C3:Store.acc 46709%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 48503%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))by route.
 have C4:Store.acc 3387%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 46709%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))by route.
 by rewrite C4 C3 C2 C1 C0 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
End Actual.
Theorem actual_two_views choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 46310%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)
 (if is_zero(Store.acc 47215%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then Store.acc 46310%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)
 else Store.acc 47252%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after 46310%num 39 1344%num NutProof.FrontendPCBindings.FrontendPCBindings.pc_decl_prefix NutProof.FrontendPCBindings.FrontendPCBindings.pc_decl_suffix
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)NutProof.FrontendPCBindings.FrontendPCBindings.pc_decl_split NutProof.FrontendPCBindings.FrontendPCBindings.pc_decl_after NutProof.FrontendPCBindings.FrontendPCBindings.pc_pending_frame.
 rewrite Carry. case Capture:(is_zero(Store.acc 47215%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))).
 - exact(actual_hold before Capture).
 - exact(actual_capture before Capture).
Qed.
Print Assumptions actual_two_views.
Print Assumptions ibf_output_pc.
Print Assumptions decoder_input_pc.
End FrontendPCTransport.
