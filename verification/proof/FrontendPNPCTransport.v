From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel FrontendPNPCBindings DUTIssueInstructionHold ParameterizedRFTransitionCone.
Module FrontendPNPCTransport.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module B:=FrontendPNPCBindings.FrontendPNPCBindings.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Ltac typed actual_view:=apply(B.field_type actual_view);cbn[B.typed_fields List.In];tauto.
Ltac control_pending:=apply B.control_equation_pending;cbn[B.control_equation_statements List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem actual_capture:
 is_zero(Store.acc 47215%num(L.lane_store view))=false ->
 Store.acc 46308%num(C.next_registers(V.view_state view))=C.fit(Fuint 39)(Store.acc 47251%num(L.lane_store view)).
Proof.
 move=>Enable.
 exact(L.lane_enabled_capture view 46308%num 39 1344%num 46307%num 47215%num 47251%num
 B.pc_decl_prefix B.pc_decl_suffix B.pc_drive_prefix B.pc_drive_suffix
 B.pc_decl_split B.pc_drive_split B.pc_reg_member B.pc_decl_before B.pc_decl_after B.pc_drive_after
 ltac:(control_pending)ltac:(typed view)ltac:(typed view)Enable).
Qed.
Theorem actual_hold:
 is_zero(Store.acc 47215%num(L.lane_store view))=true ->
 Store.acc 46308%num(C.next_registers(V.view_state view))=C.fit(Fuint 39)(Store.acc 46308%num(L.lane_store view)).
Proof.
 move=>Enable.
 exact(DUTIssueInstructionHold.DUTIssueInstructionHold.lane_disabled_hold view 46308%num 39 1344%num 46307%num 47215%num 47251%num
 B.pc_decl_prefix B.pc_decl_suffix B.pc_drive_prefix B.pc_drive_suffix
 B.pc_decl_split B.pc_drive_split B.pc_reg_member B.pc_decl_before B.pc_decl_after B.pc_drive_after
 ltac:(control_pending)ltac:(typed view)ltac:(typed view)Enable).
Qed.
Lemma reference sink source:
 List.In(@Sfcnct VarOrder.T sink(@Eref VarOrder.T source))B.route_statements ->
 List.In(sink,Fuint 39)B.typed_fields ->
 Store.acc sink(L.lane_store view)=C.fit(Fuint 39)(Store.acc source(L.lane_store view)).
Proof.
 move=>Member Typ. exact(L.lane_reference_connection view sink source 39
 (B.route_pending _ Member)(B.field_type view _ _ Typ)).
Qed.
Ltac route:=apply reference;cbn[B.route_statements B.typed_fields List.In];tauto.
Theorem ibf_output_pc:
 Store.acc 47251%num(L.lane_store view)=C.fit(Fuint 39)(Store.acc 51298%num(L.lane_store view)).
Proof. route. Qed.
Theorem decoder_input_pc:
 Store.acc 3386%num(L.lane_store view)=C.fit(Fuint 39)(Store.acc 46308%num(L.lane_store view)).
Proof.
 have C0:Store.acc 46481%num(L.lane_store view)=C.fit(Fuint 39)(Store.acc 46308%num(L.lane_store view))by route.
 have C1:Store.acc 48388%num(L.lane_store view)=C.fit(Fuint 39)(Store.acc 46481%num(L.lane_store view))by route.
 have C2:Store.acc 48502%num(L.lane_store view)=C.fit(Fuint 39)(Store.acc 48388%num(L.lane_store view))by route.
 have C3:Store.acc 46708%num(L.lane_store view)=C.fit(Fuint 39)(Store.acc 48502%num(L.lane_store view))by route.
 have C4:Store.acc 3386%num(L.lane_store view)=C.fit(Fuint 39)(Store.acc 46708%num(L.lane_store view))by route.
 by rewrite C4 C3 C2 C1 C0 !P.fit_idempotent.
Qed.
End Actual.
Theorem actual_two_views choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 Store.acc 46308%num(L.lane_store after)=C.fit(Fuint 39)
 (if is_zero(Store.acc 47215%num(L.lane_store before))then Store.acc 46308%num(L.lane_store before)
 else Store.acc 47251%num(L.lane_store before)).
Proof.
 have Carry:=L.lane_current_carry after 46308%num 39 1344%num B.pc_decl_prefix B.pc_decl_suffix
 (V.view_state before)(V.view_root before)B.pc_decl_split B.pc_decl_after B.pc_pending_frame.
 rewrite Carry. case Capture:(is_zero(Store.acc 47215%num(L.lane_store before))).
 - exact(actual_hold before Capture).
 - exact(actual_capture before Capture).
Qed.
Print Assumptions actual_two_views.
Print Assumptions ibf_output_pc.
Print Assumptions decoder_input_pc.
End FrontendPNPCTransport.
