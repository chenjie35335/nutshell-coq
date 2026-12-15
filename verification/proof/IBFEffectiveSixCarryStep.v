From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require ReferenceImmediateMuxSemantics IBFCarryPCOwnerHistory DUTIBFStateBindings IBFCarryPCBindings.
Module IBFEffectiveSixCarryStep.








Definition nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_9736;lo_module_0_stmt_9737;lo_module_0_stmt_9738;lo_module_0_stmt_9739;lo_module_0_stmt_9740;lo_module_0_stmt_9741;lo_module_0_stmt_9742;lo_module_0_stmt_9743;lo_module_0_stmt_9744;lo_module_0_stmt_9745;lo_module_0_stmt_9746;lo_module_0_stmt_9747;lo_module_0_stmt_9748;lo_module_0_stmt_9749;lo_module_0_stmt_9750;lo_module_0_stmt_9751;lo_module_0_stmt_9752;lo_module_0_stmt_9753;lo_module_0_stmt_9754;lo_module_0_stmt_9755;lo_module_0_stmt_9756;lo_module_0_stmt_9757;lo_module_0_stmt_9758;lo_module_0_stmt_9759;lo_module_0_stmt_9760;lo_module_0_stmt_9761;lo_module_0_stmt_9762;lo_module_0_stmt_9763;lo_module_0_stmt_9764;lo_module_0_stmt_9765;lo_module_0_stmt_9766;lo_module_0_stmt_9767;lo_module_0_stmt_9768;lo_module_0_stmt_9769;lo_module_0_stmt_9770;lo_module_0_stmt_9771;lo_module_0_stmt_9772;lo_module_0_stmt_9773;lo_module_0_stmt_9774;lo_module_0_stmt_9775;lo_module_0_stmt_9776;lo_module_0_stmt_9777;lo_module_0_stmt_9778;lo_module_0_stmt_9779;lo_module_0_stmt_9780;lo_module_0_stmt_9781;lo_module_0_stmt_9782;lo_module_0_stmt_9783;lo_module_0_stmt_9828;lo_module_0_stmt_9829;lo_module_0_stmt_9838;lo_module_0_stmt_9839;lo_module_0_stmt_9840;lo_module_0_stmt_9841;lo_module_0_stmt_9842;lo_module_0_stmt_9843;lo_module_0_stmt_9844;lo_module_0_stmt_9845;lo_module_0_stmt_9846;lo_module_0_stmt_9848;lo_module_0_stmt_9850;lo_module_0_stmt_9851;lo_module_0_stmt_9855;lo_module_0_stmt_9856;lo_module_0_stmt_9866;lo_module_0_stmt_9868;lo_module_0_stmt_9881;lo_module_0_stmt_9882;lo_module_0_stmt_9883;lo_module_0_stmt_9884;lo_module_0_stmt_9885;lo_module_0_stmt_9886;lo_module_0_stmt_9887;lo_module_0_stmt_9888;lo_module_0_stmt_9889;lo_module_0_stmt_9891;lo_module_0_stmt_9893;lo_module_0_stmt_9897;lo_module_0_stmt_9899;lo_module_0_stmt_9906;lo_module_0_stmt_9907;lo_module_0_stmt_9909;lo_module_0_stmt_9910;lo_module_0_stmt_9914;lo_module_0_stmt_9918;lo_module_0_stmt_9923;lo_module_0_stmt_9932;lo_module_0_stmt_9941].
Definition positions:seq nat:=[::9736;9737;9738;9739;9740;9741;9742;9743;9744;9745;9746;9747;9748;9749;9750;9751;9752;9753;9754;9755;9756;9757;9758;9759;9760;9761;9762;9763;9764;9765;9766;9767;9768;9769;9770;9771;9772;9773;9774;9775;9776;9777;9778;9779;9780;9781;9782;9783;9828;9829;9838;9839;9840;9841;9842;9843;9844;9845;9846;9848;9850;9851;9855;9856;9866;9868;9881;9882;9883;9884;9885;9886;9887;9888;9889;9891;9893;9897;9899;9906;9907;9909;9910;9914;9918;9923;9932;9941].
Definition source_at position:=reference_type_position_statement(Nat.div position 128,Nat.modulo position 128).
Lemma rows:nodes=map source_at positions. Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid:all(fun p=>ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position(Nat.div p 128,Nat.modulo p 128))positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma are_nodes:all(fun st=>match st with Snode _ _=>true|_=>false end)nodes=true.
Proof. reflexivity. Qed.
Definition frontier(extra b0 b1 b2 b3 ov ready:bool):=[::
 (51294%num,(Fuint 2,from_nat 2(if extra then 1 else 0)));
 (51406%num,(Fuint 3,from_nat 3 6));(51324%num,(Fuint 1,[::false]));
 (46500%num,(Fuint 4,[::b0;b1;b2;b3]));(46570%num,(Fuint 1,[::true]));
 (46226%num,(Fuint 1,[::ov]));(46490%num,(Fuint 1,[::ready]));(46488%num,(Fuint 1,[::false]))].
Definition targets(extra b2:bool):seq(VarOrder.T*(fgtyp*bits)):=[::
 (51334%num,(Fuint 1,[::true]));(51345%num,(Fuint 1,[:: ~~extra]));(51363%num,(Fuint 1,[::extra]));
 (51391%num,(Fuint 1,[::b2]));(51397%num,(Fuint 1,[:: ~~b2]));(51419%num,(Fuint 1,[::b2]));(51424%num,(Fuint 1,[:: ~~b2]));
 (51293%num,(Fuint 2,from_nat 2(if b2 then 3 else 2)))].
Lemma certificate extra b0 b1 b2 b3 ov ready:
 all(fun t=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target t.1 t.2.1 t.2.2
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier extra b0 b1 b2 b3 ov ready)nodes))(targets extra b2)=true.
Proof. destruct extra,b0,b1,b2,b3,ov,ready;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Local Opaque ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
Proof.
 apply List.Forall_forall. move=>st Member.
 have Node:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ are_nodes Member.
 rewrite rows in Member. apply List.in_map_iff in Member as[p[Same Member]].
 have Valid:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 destruct st;try discriminate.
 exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(Nat.div p 128,Nat.modulo p 128)_ _ Same Valid).
Qed.
Lemma target extra b0 b1 b2 b3 ov ready id typ word:
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier extra b0 b1 b2 b3 ov ready) ->
 List.In(id,(typ,word))(targets extra b2) ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ /\Store.acc id(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=word.
Proof.
 move=>Front Member.
 have Cert:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _(certificate extra b0 b1 b2 b3 ov ready)Member.
 exact(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound(frontier extra b0 b1 b2 b3 ov ready)nodes id typ word choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)Front equations Cert).
Qed.
Theorem actual_controls extra b0 b1 b2 b3 ov ready:
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier extra b0 b1 b2 b3 ov ready) ->
 NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=true /\
 TE.vtyp 51293%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 Store.acc 51293%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2(if b2 then 3 else 2).
Proof.
 move=>Front.
 have[_ G0]:=target extra b0 b1 b2 b3 ov ready 51334%num(Fuint 1)[::true]Front ltac:(cbn[targets List.In];tauto).
 have[_ G1]:=target extra b0 b1 b2 b3 ov ready 51345%num(Fuint 1)[:: ~~extra]Front ltac:(cbn[targets List.In];tauto).
 have[_ G2]:=target extra b0 b1 b2 b3 ov ready 51363%num(Fuint 1)[::extra]Front ltac:(cbn[targets List.In];tauto).
 have[_ G3]:=target extra b0 b1 b2 b3 ov ready 51391%num(Fuint 1)[::b2]Front ltac:(cbn[targets List.In];tauto).
 have[_ G4]:=target extra b0 b1 b2 b3 ov ready 51397%num(Fuint 1)[:: ~~b2]Front ltac:(cbn[targets List.In];tauto).
 have[_ G5]:=target extra b0 b1 b2 b3 ov ready 51419%num(Fuint 1)[::b2]Front ltac:(cbn[targets List.In];tauto).
 have[_ G6]:=target extra b0 b1 b2 b3 ov ready 51424%num(Fuint 1)[:: ~~b2]Front ltac:(cbn[targets List.In];tauto).
 split.
 - rewrite /NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite G0 G1 G2 G3 G4 G5 G6. by destruct extra,b2.
 - exact(target extra b0 b1 b2 b3 ov ready 51293%num(Fuint 2)(from_nat 2(if b2 then 3 else 2))Front ltac:(cbn[targets List.In];tauto)).
Qed.
Theorem actual_next extra b0 b1 b2 b3 ov ready:
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier extra b0 b1 b2 b3 ov ready) ->
 is_zero(Store.acc 46571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 51288%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 51294%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2(if b2 then 3 else 2).
Proof.
 move=>Front Reset. have[Overwrite[ControlType Control]]:=actual_controls extra b0 b1 b2 b3 ov ready Front.
 split;first by rewrite(NutProof.IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.actual_next view)Overwrite.
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view 51294%num 2 46572%num NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_suffix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_prefix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_suffix NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_split NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_reg_member NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_before NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_decl_after NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_drive_after.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 51294%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true))in Value.
 unfold NutProof.DUTIBFStateBindings.DUTIBFStateBindings.state_driver_body in Value. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ControlType !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Reset Control in Value.
 change(Some(from_nat 2(if b2 then 3 else 2))=Some word)in Value.
 have Same:=Some_inj Value. rewrite Next -Same.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(size_from_nat _ _).
Qed.
End Actual.
Print Assumptions actual_next.
End IBFEffectiveSixCarryStep.
