From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require EXFunctionHistoryRaw EXTokenHistoryValidity EXValidFields EXValidBindings MscratchPhaseControl EffectiveWriteIntent ReferenceImmediateMuxSemantics.
Module EXNormalALUValid.








Definition fields:seq(VarOrder.T*fgtyp):=[::(7967%num,Fuint 3);(8009%num,Fuint 1);(7951%num,Fuint 1);(41621%num,Fuint 1)].
Lemma initial:all X0TypeEnvironment.X0TypeEnvironment.wire_initial_check fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma frames:all(fun f=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1)lo_module_0_stmts)fields=true.
Proof. vm_compute;reflexivity. Qed.
Definition nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_21631;lo_module_0_stmt_21632;lo_module_0_stmt_21633;lo_module_0_stmt_21634;lo_module_0_stmt_21755].
Definition front:seq(VarOrder.T*(fgtyp*bits)):=
 [::(7967%num,(Fuint 3,from_nat 3 0));(8009%num,(Fuint 1,[::true]));(7951%num,(Fuint 1,[::false]))].
Lemma certificate:NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 41620%num(Fuint 1)[::true](NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow front nodes)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma port_not_register:~~(41621%num \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma port_pending:List.In(@Sfcnct VarOrder.T 41621%num(@Eref VarOrder.T 41620%num))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. unfold firrtl.LoCircuit.LoCircuit.pending;apply List.filter_In;split.
 - exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member(171,8)Logic.eq_refl).
 - exact port_not_register.
Qed.
Local Opaque firrtl.LoCircuit.LoCircuit.pending NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma field_type id typ:List.In(id,typ)fields ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof. move=>In.
 have Init:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial In.
 have Frame:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ frames In.
 cbn[X0TypeEnvironment.X0TypeEnvironment.wire_initial_check]in Init. move/eqP:Init=>Init.
 exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view id typ Init Frame).
Qed.
Lemma equations:List.Forall(NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
Proof. unfold nodes.
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(168,127)_ _(erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(169,0)_ _(erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(169,1)_ _(erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(169,2)_ _(erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(169,123)_ _(erefl _)(erefl true))|]. constructor.
Qed.
Lemma actual_gate:
 Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0 ->
 Store.acc 8009%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc 7951%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 41621%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Unit Valid Flush.
 have Front:NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)front.
 { unfold front. repeat constructor.
   - exact(field_type 7967%num(Fuint 3)ltac:(cbn[fields List.In];tauto)).
   - exact Unit.
   - exact(field_type 8009%num(Fuint 1)ltac:(cbn[fields List.In];tauto)).
   - exact Valid.
   - exact(field_type 7951%num(Fuint 1)ltac:(cbn[fields List.In];tauto)).
   - exact Flush. }
 have[_ Value]:=NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound front nodes 41620%num(Fuint 1)[::true]choices phase[::] _ _ Front equations certificate.
 have Port:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41621%num 41620%num 1 port_pending(field_type 41621%num(Fuint 1)ltac:(cbn[fields List.In];tauto)).
 by rewrite Port Value.
Qed.
End Actual.
Theorem actual_owner_valid choices k states tokens stores previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner:
 NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc 7951%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0 ->Store.acc 41621%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Origin Slot Flush Unit.
 have Tokens:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k states tokens stores Origin.
 have[EXValid _]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens Tokens(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 rewrite Slot /NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied /NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.active in EXValid.
 have Active:is_zero(Store.acc 8009%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { case Zero:(is_zero(Store.acc 8009%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in EXValid|-*;first discriminate EXValid. reflexivity. }
 have TV:=EXValidFields.EXValidFields.control_type view 8009%num 1 ltac:(cbn[EXValidBindings.EXValidBindings.control_frontier List.In];tauto).
 have[v Valid]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 8009%num 7680%num
 ltac:(apply EXValidBindings.EXValidBindings.control_equation_pending;cbn[EXValidBindings.EXValidBindings.control_equation_statements List.In];tauto)TV.
 have ValidWord:Store.acc 8009%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { rewrite Valid in Active. destruct v;last discriminate Active. exact Valid. }
 have[_ Width]:=MscratchPhaseControl.MscratchPhaseControl.csr_flush_equal_and_width view.
 have FlushWord:Store.acc 7951%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by rewrite(is_zero_zeros Flush)Width.
 exact(actual_gate view Unit ValidWord FlushWord).
Qed.
Print Assumptions actual_owner_valid.
End EXNormalALUValid.
