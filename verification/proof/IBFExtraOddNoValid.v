From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics IBF101ProtocolBindings DUTIBFControlFields.
Module IBFExtraOddNoValid.








Definition nodes:seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_9736;lo_module_0_stmt_9737;lo_module_0_stmt_9738;lo_module_0_stmt_9739;lo_module_0_stmt_9740;lo_module_0_stmt_9741;lo_module_0_stmt_9742;lo_module_0_stmt_9743;lo_module_0_stmt_9744;lo_module_0_stmt_9745;lo_module_0_stmt_9746;lo_module_0_stmt_9747;lo_module_0_stmt_9748;lo_module_0_stmt_9749;lo_module_0_stmt_9750;lo_module_0_stmt_9751;lo_module_0_stmt_9752;lo_module_0_stmt_9753;lo_module_0_stmt_9754;lo_module_0_stmt_9755;lo_module_0_stmt_9756;lo_module_0_stmt_9757;lo_module_0_stmt_9758;lo_module_0_stmt_9759;lo_module_0_stmt_9760;lo_module_0_stmt_9761;lo_module_0_stmt_9762;lo_module_0_stmt_9763;lo_module_0_stmt_9764;lo_module_0_stmt_9765;lo_module_0_stmt_9766;lo_module_0_stmt_9767;lo_module_0_stmt_9768;lo_module_0_stmt_9769;lo_module_0_stmt_9770;lo_module_0_stmt_9771;lo_module_0_stmt_9772;lo_module_0_stmt_9829;lo_module_0_stmt_9830;lo_module_0_stmt_9851;lo_module_0_stmt_9855;lo_module_0_stmt_9856;lo_module_0_stmt_9873;lo_module_0_stmt_9912;lo_module_0_stmt_9916;lo_module_0_stmt_9920;lo_module_0_stmt_9929].
Definition front a b c d e f r (valid:bits):seq(VarOrder.T*(fgtyp*bits)) :=
 [::(51406%num,(Fuint 3,[::true;a;b]));(51294%num,(Fuint 2,[::true;false]));
 (46500%num,(Fuint 4,[::c;d;e;f]));(51324%num,(Fuint 1,[::r]));(46570%num,(Fuint 1,valid))].
Lemma certificate a b c d e f r valid:
 NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51342%num(Fuint 1)[::false](NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow(front a b c d e f r valid)nodes)=true.
Proof. destruct a,b,c,d,e,f,r;vm_compute;reflexivity. Qed.
Lemma shape_one (word:bits):size word= 1 ->exists bit,word=[::bit].
Proof. destruct word as[|a[|b tail]];cbn[size];try discriminate. move=>_;exists a;reflexivity. Qed.
Lemma shape_four (word:bits):size word= 4 ->exists a b c d,word=[::a;b;c;d].
Proof. destruct word as[|a [|b [|c [|d [|e tail]]]]];cbn[size];try discriminate. move=>_;exists a,b,c,d;reflexivity. Qed.
Lemma shape_odd_three (word:bits):size word= 3 ->lsb word=true ->exists a b,word=[::true;a;b].
Proof. destruct word as[|x [|a [|b [|c tail]]]];cbn[size lsb];try discriminate. move=>_ X;destruct x;[exists a,b;reflexivity|discriminate X]. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equations:List.Forall(NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
Proof. unfold nodes.
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,8) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,9) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,10) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,11) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,12) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,13) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,14) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,15) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,16) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,17) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,18) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,19) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,20) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,21) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,22) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,23) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,24) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,25) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,26) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,27) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,28) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,29) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,30) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,31) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,32) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,33) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,34) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,35) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,36) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,37) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,38) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,39) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,40) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,41) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,42) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,43) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,44) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,101) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,102) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,123) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (76,127) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (77,0) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (77,17) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (77,56) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (77,60) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (77,64) _ _ (erefl _)(erefl true))|].
 constructor;[exact(NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (77,73) _ _ (erefl _)(erefl true))|].
 constructor.
Qed.
Theorem can_go_odd_typed a b c d e f r:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true;false] ->
 Store.acc 51406%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true;a;b] ->
 Store.acc 46500%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::c;d;e;f] ->
 Store.acc 51324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::r] ->
 TE.vtyp 51342%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\ Store.acc 51342%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>State Offset Branch RVC.
 have Front:NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(front a b c d e f r(Store.acc 46570%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 { unfold front. repeat constructor.
   - exact(NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 51406%num(Fuint 3)ltac:(cbn[NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto)).
   - exact Offset.
   - exact(NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 51294%num(Fuint 2)ltac:(cbn[NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto)).
   - exact State.
   - exact(NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 46500%num(Fuint 4)ltac:(cbn[NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto)).
   - exact Branch.
   - exact(NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 51324%num(Fuint 1)ltac:(cbn[NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto)).
   - exact RVC.
   - exact(NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 46570%num(Fuint 1)ltac:(cbn[NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto)). }
 exact(NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::] _ _ Front equations(certificate a b c d e f r _)).
Qed.
Theorem valid_odd_fields a b c d e f r:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true;false] ->
 Store.acc 51406%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true;a;b] ->
 Store.acc 46500%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::c;d;e;f] ->
 Store.acc 51324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::r] ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51301%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>State Offset Branch RVC Flush.
 have[CanType CanValue]:=can_go_odd_typed a b c d e f r State Offset Branch RVC.
 have[_ Gate]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51334%num _
   (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,100) _ _ (erefl _)(erefl true))(erefl true).
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Gate.
 cbn[LoFirrtl.type_of_fexpr]in Gate.
 rewrite(DUTIBFControlFields.DUTIBFControlFields.field_type view 46488%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Flush in Gate.
 change(Store.acc 51334%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Gate.
 have[ValidType[word[Value Sink]]]:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,82)51320%num(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51342%num))(erefl _)(erefl true).
 have Cond:LoFormalExpr.LoFormalExpr.formal_value_at choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51320%num)[::0](@Eref VarOrder.T 51334%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Some[::true] by exact(f_equal Some Gate).
 have Defined:=LoFormalExpr.LoFormalExpr.true_validif_value choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51320%num)[::](@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51342%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)[::true](Store.acc 51342%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))Cond Logic.eq_refl Logic.eq_refl.
 change(LoFormalExpr.LoFormalExpr.formal_value choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51320%num)(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51342%num))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Some(Store.acc 51342%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Defined.
 rewrite Defined in Value. have Same:=Some_inj Value.
 cbn[LoFirrtl.type_of_fexpr]in ValidType,Sink. rewrite CanType in ValidType,Sink.
 have Zero20:Store.acc 51320%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite Sink -Same CanValue.
 have[AliasType Alias]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51319%num _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,103) _ _ (erefl _)(erefl true))(erefl true).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Alias. cbn[LoFirrtl.type_of_fexpr]in AliasType,Alias. rewrite ValidType in AliasType,Alias.
 have Zero19:Store.acc 51319%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite Alias Zero20.
 have[_ Output]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51301%num _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(77,104) _ _ (erefl _)(erefl true))(erefl true).
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Output. cbn[LoFirrtl.type_of_fexpr]in Output.
 rewrite(NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 46570%num(Fuint 1)ltac:(cbn[NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto))AliasType Zero19 in Output.
 cbn[LoFirrtl.ebinop_op Nat.max Nat.sub]in Output. rewrite ?zext0 in Output.
 rewrite Output maxnn. case:(Store.acc 46570%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=>[|bit tail];first reflexivity.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low andB_cons low_cons low0. destruct bit;reflexivity.
Qed.
Theorem actual_extra_odd_no_valid:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true;false] ->
 lsb(Store.acc 51406%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 51301%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>State Odd Flush.
 have[OffsetType[ow[OV OS]]]:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(75,115)51406%num _ (erefl _)(erefl true).
 have OffsetWidth:size(Store.acc 51406%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3.
 { rewrite OS -OffsetType(NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 51406%num(Fuint 3)ltac:(cbn[NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto))NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have[RVCType[rw[RV RS]]]:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,7)51324%num _ (erefl _)(erefl true).
 have RVCWidth:size(Store.acc 51324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 1.
 { rewrite RS -RVCType(NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 51324%num(Fuint 1)ltac:(cbn[NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto))NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have Pending:=DUTIBFControlFields.DUTIBFControlFields.connection_pending 15631 46500%num 46499%num ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto).
 have[bw[BV BS]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 46500%num(@Eref VarOrder.T 46499%num)Pending.
 have BranchWidth:size(Store.acc 46500%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 4.
 { rewrite BS(NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.field_type view 46500%num(Fuint 4)ltac:(cbn[NutProof.IBF101ProtocolBindings.IBF101ProtocolBindings.fields List.In];tauto))NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have[a[b Offset]]:=shape_odd_three _ OffsetWidth Odd.
 have[c[d[e[f Branch]]]]:=shape_four _ BranchWidth.
 have[r RVC]:=shape_one _ RVCWidth.
 exact(valid_odd_fields a b c d e f r State Offset Branch RVC Flush).
Qed.
End Actual.
Print Assumptions actual_extra_odd_no_valid.
End IBFExtraOddNoValid.
