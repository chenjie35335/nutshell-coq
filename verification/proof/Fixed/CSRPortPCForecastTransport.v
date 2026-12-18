From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution CSRPortPCForecastBindings PCRegisterCapture.
Module CSRPortPCForecastTransport.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Ltac typed actual_view:=apply(NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.field_type actual_view);cbn[NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.typed_fields List.In];tauto.
Ltac control_pending:=apply NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.control_equation_pending;cbn[NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.control_equation_statements List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_capture:
 is_zero(Store.acc 82683%num(ActualRegisterLane.lane_store view))=false ->
 Store.acc 81523%num(firrtl.LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 82719%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Enable.
 exact(PCRegisterCapture.PCRegisterCapture.lane_enabled_capture view 81523%num 39 1344%num 81522%num 82683%num 82719%num
 NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_decl_prefix NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_decl_suffix NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_drive_prefix NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_drive_suffix
 NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_decl_split NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_drive_split NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_reg_member NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_decl_before NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_decl_after NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_drive_after
 ltac:(control_pending)ltac:(typed view)ltac:(typed view)Enable).
Qed.
Theorem actual_hold:
 is_zero(Store.acc 82683%num(ActualRegisterLane.lane_store view))=true ->
 Store.acc 81523%num(firrtl.LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 81523%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Enable.
 exact(PCRegisterCapture.PCRegisterCapture.lane_disabled_hold view 81523%num 39 1344%num 81522%num 82683%num 82719%num
 NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_decl_prefix NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_decl_suffix NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_drive_prefix NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_drive_suffix
 NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_decl_split NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_drive_split NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_reg_member NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_decl_before NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_decl_after NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_drive_after
 ltac:(control_pending)ltac:(typed view)ltac:(typed view)Enable).
Qed.
Lemma reference sink source:
 List.In(@Sfcnct VarOrder.T sink(@Eref VarOrder.T source))NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.route_statements ->
 List.In(sink,Fuint 39)NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.typed_fields ->
 Store.acc sink(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc source(ActualRegisterLane.lane_store view)).
Proof.
 move=>Member Typ. exact(ActualRegisterLane.lane_reference_connection view sink source 39
 (NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.route_pending _ Member)(NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.field_type view _ _ Typ)).
Qed.
Ltac route:=apply reference;cbn[NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.route_statements NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.typed_fields List.In];tauto.
Theorem ibf_output_pc:
 Store.acc 82719%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 86766%num(ActualRegisterLane.lane_store view)).
Proof. route. Qed.
Theorem decoder_input_pc:
 Store.acc 3386%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 81523%num(ActualRegisterLane.lane_store view)).
Proof.
 have C0:Store.acc 81696%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 81523%num(ActualRegisterLane.lane_store view))by route.
 have C1:Store.acc 83856%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 81696%num(ActualRegisterLane.lane_store view))by route.
 have C2:Store.acc 83970%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 83856%num(ActualRegisterLane.lane_store view))by route.
 have C3:Store.acc 81923%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 83970%num(ActualRegisterLane.lane_store view))by route.
 have C4:Store.acc 3386%num(ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 81923%num(ActualRegisterLane.lane_store view))by route.
 by rewrite C4 C3 C2 C1 C0 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
End Actual.
Theorem actual_two_views choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 81523%num(ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)
 (if is_zero(Store.acc 82683%num(ActualRegisterLane.lane_store before))then Store.acc 81523%num(ActualRegisterLane.lane_store before)
 else Store.acc 82719%num(ActualRegisterLane.lane_store before)).
Proof.
 have Carry:=ActualRegisterLane.lane_current_carry after 81523%num 39 1344%num NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_decl_prefix NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_decl_suffix
 (ActualFlatEdgeView.view_state before)(ActualFlatEdgeView.view_root before)NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_decl_split NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_decl_after NutFixed.CSRPortPCForecastBindings.CSRPortPCForecastBindings.pc_pending_frame.
 rewrite Carry. case Capture:(is_zero(Store.acc 82683%num(ActualRegisterLane.lane_store before))).
 - exact(actual_hold before Capture).
 - exact(actual_capture before Capture).
Qed.
Print Assumptions actual_two_views.
Print Assumptions ibf_output_pc.
Print Assumptions decoder_input_pc.
End CSRPortPCForecastTransport.
