From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require ParameterizedRFTransitionCone MDUDividerCaptureBindings TypeFlowCertificates NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes MDUDividerRegister44505 MDUDividerRegister44503 MDUDividerRegister44501 MDUDividerRegister44499.
Module MDUDividerCaptureFields.




Definition fields:seq(VarOrder.T*fgtyp):=[::(44390%num,Fuint 64);(44388%num,Fuint 64);(44386%num,Fuint 1);(44505%num,Fuint 1);(44503%num,Fuint 1);(44501%num,Fuint 64);(44499%num,Fuint 65)].
Definition targets:seq(VarOrder.T*fgtyp):=[::(44879%num,Fuint 1);(44875%num,Fuint 1);(44874%num,Fuint 64);(44872%num,Fuint 65);(44504%num,Fuint 1);(44502%num,Fuint 1);(44500%num,Fuint 64);(44498%num,Fuint 65)].
Definition types_checked:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with
 Some table=>all(fun field=>TE.find field.1 table==Some field.2)fields|None=>false end.
Lemma types_certificate:types_checked=true.
Proof. vm_compute. reflexivity. Qed.
Lemma nodes_certificate:all(fun st=>match st with Snode _ _=>true|_=>false end)NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements=true.
Proof. vm_compute. reflexivity. Qed.
Lemma target_certificate:all(fun field=>TypeFlowCertificates.check_type_targets[::field.1]field.2
 (TypeFlowCertificates.propagate_node_types NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements(TypeFlowCertificates.frontier_type_table fields)))targets=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma field_type id typ:List.In(id,typ)fields ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Checked:=types_certificate. unfold types_checked in Checked. rewrite Run in Checked.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Checked Member.
 move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Lemma equation sink body:List.In(@Snode VarOrder.T sink body)NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)sink body.
Proof. move=>Member. exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _(NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.pending _ Member)). Qed.
Lemma target_type id typ:List.In(id,typ)targets ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member.
 have Frontiers:TypeFlowCertificates.frontier_type_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)fields.
 { apply List.Forall_forall. move=>[identifier declared]In. exact(field_type _ _ In). }
 have Equations:List.Forall(TypeFlowCertificates.type_node_equation(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements.
 { apply List.Forall_forall. move=>st In.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ nodes_certificate In.
   destruct st;try discriminate Tag. exact(proj1(equation _ _ In)). }
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ target_certificate Member.
 exact(TypeFlowCertificates.checked_type_targets_sound fields NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements[::id]typ(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Frontiers Equations Check id(or_introl Logic.eq_refl)).
Qed.
Lemma capture_mux sink reg source width:
 List.In(reg,Fuint width)fields ->List.In(source,Fuint width)targets ->
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T 44523%num)(@Eref VarOrder.T source)(@Eref VarOrder.T reg)))NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint width)
 (if is_zero(Store.acc 44523%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc reg(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Reg Source Member.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(equation sink _ Member)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(field_type _ _ Reg)(target_type _ _ Source)maxnn Nat.max_id subnn !zext0 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 case(is_zero(Store.acc 44523%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Theorem next_fields:
 Store.acc 44505%num(LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit(Fuint 1)
 (if is_zero(Store.acc 44523%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 44505%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 44879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 44503%num(LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit(Fuint 1)
 (if is_zero(Store.acc 44523%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 44503%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 44875%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 44501%num(LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit(Fuint 64)
 (if is_zero(Store.acc 44523%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 44874%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 44499%num(LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit(Fuint 65)
 (if is_zero(Store.acc 44523%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 44872%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have ASign:=capture_mux 44504%num 44505%num 44879%num 1 ltac:(cbn[fields List.In];tauto)ltac:(cbn[targets List.In];tauto)ltac:(cbn[NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto).
 have QSign:=capture_mux 44502%num 44503%num 44875%num 1 ltac:(cbn[fields List.In];tauto)ltac:(cbn[targets List.In];tauto)ltac:(cbn[NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto).
 have Divisor:=capture_mux 44500%num 44501%num 44874%num 64 ltac:(cbn[fields List.In];tauto)ltac:(cbn[targets List.In];tauto)ltac:(cbn[NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto).
 have Dividend:=capture_mux 44498%num 44499%num 44872%num 65 ltac:(cbn[fields List.In];tauto)ltac:(cbn[targets List.In];tauto)ltac:(cbn[NutProof.MDUDividerCaptureBindings.MDUDividerCaptureBindings.statements List.In];tauto).
 rewrite(MDUDividerRegister44505.MDUDividerRegister44505.actual_next view)ASign
 (MDUDividerRegister44503.MDUDividerRegister44503.actual_next view)QSign
 (MDUDividerRegister44501.MDUDividerRegister44501.actual_next view)Divisor
 (MDUDividerRegister44499.MDUDividerRegister44499.actual_next view)Dividend !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 repeat split;reflexivity.
Qed.
End Actual.
Theorem current_fields choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 44505%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=LoCircuit.LoCircuit.fit(Fuint 1)
 (if is_zero(Store.acc 44523%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then Store.acc 44505%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)else Store.acc 44879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)) /\
 Store.acc 44503%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=LoCircuit.LoCircuit.fit(Fuint 1)
 (if is_zero(Store.acc 44523%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then Store.acc 44503%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)else Store.acc 44875%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)) /\
 Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=LoCircuit.LoCircuit.fit(Fuint 64)
 (if is_zero(Store.acc 44523%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)else Store.acc 44874%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)) /\
 Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=LoCircuit.LoCircuit.fit(Fuint 65)
 (if is_zero(Store.acc 44523%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))then Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)else Store.acc 44872%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 have Carry44505:Store.acc 44505%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 44505%num(LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
 { by rewrite(MDUDividerRegister44505.MDUDividerRegister44505.actual_current choices _ _ _ _ _ _ _ before after)-(MDUDividerRegister44505.MDUDividerRegister44505.actual_next before). }
 have Carry44503:Store.acc 44503%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 44503%num(LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
 { by rewrite(MDUDividerRegister44503.MDUDividerRegister44503.actual_current choices _ _ _ _ _ _ _ before after)-(MDUDividerRegister44503.MDUDividerRegister44503.actual_next before). }
 have Carry44501:Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 44501%num(LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
 { by rewrite(MDUDividerRegister44501.MDUDividerRegister44501.actual_current choices _ _ _ _ _ _ _ before after)-(MDUDividerRegister44501.MDUDividerRegister44501.actual_next before). }
 have Carry44499:Store.acc 44499%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 44499%num(LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
 { by rewrite(MDUDividerRegister44499.MDUDividerRegister44499.actual_current choices _ _ _ _ _ _ _ before after)-(MDUDividerRegister44499.MDUDividerRegister44499.actual_next before). }
 rewrite Carry44505 Carry44503 Carry44501 Carry44499. exact(next_fields before).
Qed.
Print Assumptions current_fields.
Print Assumptions target_type.
Print Assumptions next_fields.
End MDUDividerCaptureFields.
