From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone.
From NutUpdated Require Import UpdatedStatic TLBExecution FrontendPNPCBindings PCRegisterCapture.
Module FrontendPNPCTransport.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Ltac typed actual_view:=apply(NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.field_type actual_view);cbn[NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.typed_fields List.In];tauto.
Ltac control_pending:=apply NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.control_equation_pending;cbn[NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.control_equation_statements List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_capture:
 is_zero(Store.acc 82665%num(ActualRegisterLane.lane_store view))=false ->
 Store.acc 81511%num(firrtl.LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 82701%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Enable.
 exact(PCRegisterCapture.PCRegisterCapture.lane_enabled_capture view 81511%num 39 1344%num 81510%num 82665%num 82701%num
 NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_decl_prefix NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_decl_suffix NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_drive_prefix NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_drive_suffix
 NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_decl_split NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_drive_split NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_reg_member NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_decl_before NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_decl_after NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_drive_after
 ltac:(control_pending)ltac:(typed view)ltac:(typed view)Enable).
Qed.
Theorem actual_hold:
 is_zero(Store.acc 82665%num(ActualRegisterLane.lane_store view))=true ->
 Store.acc 81511%num(firrtl.LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 81511%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Enable.
 exact(PCRegisterCapture.PCRegisterCapture.lane_disabled_hold view 81511%num 39 1344%num 81510%num 82665%num 82701%num
 NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_decl_prefix NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_decl_suffix NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_drive_prefix NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_drive_suffix
 NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_decl_split NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_drive_split NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_reg_member NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_decl_before NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_decl_after NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_drive_after
 ltac:(control_pending)ltac:(typed view)ltac:(typed view)Enable).
Qed.
Lemma reference sink source:
 List.In(@Sfcnct VarOrder.T sink(@Eref VarOrder.T source))NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.route_statements ->
 List.In(sink,Fuint 39)NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.typed_fields ->
 Store.acc sink(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc source(ActualRegisterLane.lane_store view)).
Proof.
 move=>Member Typ. exact(ActualRegisterLane.lane_reference_connection view sink source 39
 (NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.route_pending _ Member)(NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.field_type view _ _ Typ)).
Qed.
Ltac route:=apply reference;cbn[NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.route_statements NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.typed_fields List.In];tauto.
Theorem ibf_output_pc:
 Store.acc 82701%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 86748%num(ActualRegisterLane.lane_store view)).
Proof. route. Qed.
Theorem decoder_input_pc:
 Store.acc 3386%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 81511%num(ActualRegisterLane.lane_store view)).
Proof.
 have C0:Store.acc 81684%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 81511%num(ActualRegisterLane.lane_store view))by route.
 have C1:Store.acc 83838%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 81684%num(ActualRegisterLane.lane_store view))by route.
 have C2:Store.acc 83952%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 83838%num(ActualRegisterLane.lane_store view))by route.
 have C3:Store.acc 81911%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 83952%num(ActualRegisterLane.lane_store view))by route.
 have C4:Store.acc 3386%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 81911%num(ActualRegisterLane.lane_store view))by route.
 by rewrite C4 C3 C2 C1 C0 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
End Actual.
Theorem actual_two_views choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 81511%num(ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)
 (if is_zero(Store.acc 82665%num(ActualRegisterLane.lane_store before))then Store.acc 81511%num(ActualRegisterLane.lane_store before)
 else Store.acc 82701%num(ActualRegisterLane.lane_store before)).
Proof.
 have Carry:=ActualRegisterLane.lane_current_carry after 81511%num 39 1344%num NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_decl_prefix NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_decl_suffix
 (ActualFlatEdgeView.view_state before)(ActualFlatEdgeView.view_root before)NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_decl_split NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_decl_after NutUpdated.FrontendPNPCBindings.FrontendPNPCBindings.pc_pending_frame.
 rewrite Carry. case Capture:(is_zero(Store.acc 82665%num(ActualRegisterLane.lane_store before))).
 - exact(actual_hold before Capture).
 - exact(actual_capture before Capture).
Qed.
Print Assumptions actual_two_views.
Print Assumptions ibf_output_pc.
Print Assumptions decoder_input_pc.
End FrontendPNPCTransport.
