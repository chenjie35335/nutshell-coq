From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics IBF101ProtocolBindings DUTIBFControlFields.
From NutProof Require IBFIdleOddNoValid.
Module IBFOffsetSixValidByLength.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module F:=ValueFlowCertificates.ValueFlowCertificates.
Module T:=ValueFlowTypedTargets.ValueFlowTypedTargets.
Module B:=IBF101ProtocolBindings.IBF101ProtocolBindings.
Module I:=IBFIdleOddNoValid.IBFIdleOddNoValid.
Definition front(extra b0 b1 b2 b3 compressed:bool)(valid:bits):seq(VarOrder.T*(fgtyp*bits)):=
 [::(51406%num,(Fuint 3,from_nat 3 6));(51294%num,(Fuint 2,from_nat 2(if extra then 1 else 0)));
 (46500%num,(Fuint 4,[::b0;b1;b2;b3]));(51324%num,(Fuint 1,[::compressed]));(46570%num,(Fuint 1,valid))].
Lemma certificate extra b0 b1 b2 b3 compressed valid:
 T.check_typed_value_target 51342%num(Fuint 1)[::compressed](F.run_value_flow(front extra b0 b1 b2 b3 compressed valid)I.nodes)=true.
Proof. destruct extra,b0,b1,b2,b3,compressed;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp F.run_value_flow T.check_typed_value_target.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem can_go_six_typed extra b0 b1 b2 b3 compressed:
 Store.acc 51294%num(A.lane_store view)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(A.lane_store view)=from_nat 3 6 ->
 Store.acc 46500%num(A.lane_store view)=[::b0;b1;b2;b3] ->
 Store.acc 51324%num(A.lane_store view)=[::compressed] ->
 TE.vtyp 51342%num(V.view_types view)=Fuint 1 /\ Store.acc 51342%num(A.lane_store view)=[::compressed].
Proof.
 move=>State Offset Branch RVC.
 have Front:F.frontier_facts(V.view_types view)(A.lane_store view)(front extra b0 b1 b2 b3 compressed(Store.acc 46570%num(A.lane_store view))).
 { unfold front. repeat constructor.
   - exact(B.field_type view 51406%num(Fuint 3)ltac:(cbn[B.fields List.In];tauto)).
   - exact Offset.
   - exact(B.field_type view 51294%num(Fuint 2)ltac:(cbn[B.fields List.In];tauto)).
   - exact State.
   - exact(B.field_type view 46500%num(Fuint 4)ltac:(cbn[B.fields List.In];tauto)).
   - exact Branch.
   - exact(B.field_type view 51324%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto)).
   - exact RVC.
   - exact(B.field_type view 46570%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto)). }
 exact(T.checked_typed_value_target_sound _ _ _ _ _ choices phase[::] _ _ Front(I.equations view)(certificate extra b0 b1 b2 b3 compressed _)).
Qed.
Theorem valid_six_fields extra b0 b1 b2 b3 compressed:
 Store.acc 51294%num(A.lane_store view)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(A.lane_store view)=from_nat 3 6 ->
 Store.acc 46500%num(A.lane_store view)=[::b0;b1;b2;b3] ->
 Store.acc 51324%num(A.lane_store view)=[::compressed] ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->
 Store.acc 51301%num(A.lane_store view)=[::lsb(Store.acc 46570%num(A.lane_store view))&&compressed].
Proof.
 move=>State Offset Branch RVC Flush.
 have[CanType CanValue]:=can_go_six_typed extra b0 b1 b2 b3 compressed State Offset Branch RVC.
 have[_ Gate]:=P.node_legacy choices phase[::] _ _ 51334%num _
   (M.equation view(76,100) _ _ (erefl _)(erefl true))(erefl true).
 rewrite value_binary P.value_ref P.value_literal in Gate.
 cbn[LoFirrtl.type_of_fexpr]in Gate.
 rewrite(DUTIBFControlFields.DUTIBFControlFields.field_type view 46488%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Flush in Gate.
 change(Store.acc 51334%num(A.lane_store view)=[::true])in Gate.
 have[ValidType[word[Value Sink]]]:=M.equation view(77,82)51320%num(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51342%num))(erefl _)(erefl true).
 have Cond:LoFormalExpr.LoFormalExpr.formal_value_at choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51320%num)[::0](@Eref VarOrder.T 51334%num)(A.lane_store view)(V.view_types view)=Some[::true] by exact(f_equal Some Gate).
 have Defined:=LoFormalExpr.LoFormalExpr.true_validif_value choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51320%num)[::](@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51342%num)(A.lane_store view)(V.view_types view)[::true](Store.acc 51342%num(A.lane_store view))Cond Logic.eq_refl Logic.eq_refl.
 change(LoFormalExpr.LoFormalExpr.formal_value choices phase[::](LoFormalExpr.LoFormalExpr.NodeBody 51320%num)(@Evalidif VarOrder.T(@Eref VarOrder.T 51334%num)(@Eref VarOrder.T 51342%num))(A.lane_store view)(V.view_types view)=Some(Store.acc 51342%num(A.lane_store view)))in Defined.
 rewrite Defined in Value. have Same:=Some_inj Value.
 cbn[LoFirrtl.type_of_fexpr]in ValidType,Sink. rewrite CanType in ValidType,Sink.
 have Zero20:Store.acc 51320%num(A.lane_store view)=[::compressed] by rewrite Sink -Same CanValue.
 have[AliasType Alias]:=P.node_legacy choices phase[::] _ _ 51319%num _ (M.equation view(77,103) _ _ (erefl _)(erefl true))(erefl true).
 rewrite P.value_ref in Alias. cbn[LoFirrtl.type_of_fexpr]in AliasType,Alias. rewrite ValidType in AliasType,Alias.
 have Zero19:Store.acc 51319%num(A.lane_store view)=[::compressed] by rewrite Alias Zero20.
 have[_ Output]:=P.node_legacy choices phase[::] _ _ 51301%num _ (M.equation view(77,104) _ _ (erefl _)(erefl true))(erefl true).
 rewrite value_binary !P.value_ref in Output. cbn[LoFirrtl.type_of_fexpr]in Output.
 rewrite(B.field_type view 46570%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto))AliasType Zero19 in Output.
 cbn[LoFirrtl.ebinop_op Nat.max Nat.sub]in Output. rewrite ?zext0 in Output.
 rewrite Output maxnn. case:(Store.acc 46570%num(A.lane_store view))=>[|bit tail];first reflexivity.
 rewrite P.fit_uint_low andB_cons low_cons low0. destruct bit,compressed;reflexivity.
Qed.
Theorem actual_valid extra compressed:
 Store.acc 51294%num(A.lane_store view)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(A.lane_store view)=from_nat 3 6 ->
 Store.acc 51324%num(A.lane_store view)=[::compressed] ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->
 Store.acc 46226%num(A.lane_store view)=[::lsb(Store.acc 46570%num(A.lane_store view))&&compressed].
Proof.
 move=>State Offset RVC Mask.
 have Branch:=A.lane_reference_connection view 46500%num 46499%num 4 ltac:(apply(DUTIBFControlFields.DUTIBFControlFields.connection_pending 15631 46500%num 46499%num);cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have Width:size(Store.acc 46500%num(A.lane_store view))= 4 by rewrite Branch P.fit_uint_low size_low.
 have[b0[b1[b2[b3 Word]]]]:=I.shape_four _ Width.
 have Output:=valid_six_fields extra b0 b1 b2 b3 compressed State Offset Word RVC Mask.
 rewrite(A.lane_reference_connection view 46226%num 51301%num 1 ltac:(apply(DUTIBFControlFields.DUTIBFControlFields.connection_pending 9979 46226%num 51301%num);cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Output.
 case:(lsb(Store.acc 46570%num(A.lane_store view))&&compressed);reflexivity.
Qed.
End Actual.
Print Assumptions actual_valid.
End IBFOffsetSixValidByLength.
