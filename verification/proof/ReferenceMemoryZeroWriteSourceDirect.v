From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel TypeFlowCertificates LoExpressionFacts.
From NutProof Require ReferenceRFStandardSources ReferenceRFIndexedRead ReferenceX0DirectHistory ReferenceMemoryZeroWriteBindings ScalarNodeProjection.
Module ReferenceMemoryZeroWriteSourceDirect.
Lemma evaluate_zero store rows:
 List.Forall(fun r=>is_zero(Store.acc(ReferenceRFStandardSources.ReferenceRFStandardSources.control r)store)=false ->Store.acc(ReferenceRFStandardSources.ReferenceRFStandardSources.leaf r)store=zeros 5)rows ->ReferenceRFStandardSources.ReferenceRFStandardSources.evaluate store rows=zeros 5.
Proof.
 move=> Facts. induction Facts as[|r rows Value Facts IH];first reflexivity.
 change(LoCircuit.LoCircuit.fit(Fuint 5)(if is_zero(Store.acc(ReferenceRFStandardSources.ReferenceRFStandardSources.control r)store)then ReferenceRFStandardSources.ReferenceRFStandardSources.evaluate store rows else Store.acc(ReferenceRFStandardSources.ReferenceRFStandardSources.leaf r)store)=zeros 5).
 case Guard:(is_zero(Store.acc(ReferenceRFStandardSources.ReferenceRFStandardSources.control r)store)).
 - rewrite IH. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 5)).
 - rewrite(Value Guard). exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_zeros 5)).
Qed.
Definition data_port:=ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ReadPort(36247%num)[::22466%num;36246%num;36248%num;36249%num;36250%num;36251%num;36252%num;36253%num;36254%num;36255%num;36256%num;36257%num;36258%num;36259%num;36260%num;36261%num;36262%num;36263%num;36264%num;36265%num;36266%num;36267%num;36268%num;36269%num;36270%num;36271%num;36272%num;36273%num;36274%num;36275%num;36276%num](36277%num).
Lemma port_member:List.In data_port ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports.
Proof. right;left;reflexivity. Qed.
Lemma getter_member:List.In(22466%num)ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.wide_targets.
Proof. apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in. vm_compute. reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem normal_zero_index:
 low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 extract 24 20(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5 ->
 Store.acc 36247%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5.
Proof.
 move=> Normal Field.
 have Ready:List.Forall(ReferenceRFStandardSources.ReferenceRFStandardSources.ready(ActualRegisterLane.ActualRegisterLane.lane_store view))(ReferenceRFStandardSources.ReferenceRFStandardSources.rows true).
 { apply List.Forall_forall. move=> r RM. exact(ReferenceRFStandardSources.ReferenceRFStandardSources.row_value view true r RM). }
 have Tree:=ReferenceRFStandardSources.ReferenceRFStandardSources.tree_evaluate _ _ Ready(ReferenceRFStandardSources.ReferenceRFStandardSources.connected_rows true).
 rewrite ReferenceRFStandardSources.ReferenceRFStandardSources.root_rows in Tree. cbn[ReferenceRFStandardSources.ReferenceRFStandardSources.tail_value]in Tree.
 have Values:List.Forall(fun r=>is_zero(Store.acc(ReferenceRFStandardSources.ReferenceRFStandardSources.control r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc(ReferenceRFStandardSources.ReferenceRFStandardSources.leaf r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5)(ReferenceRFStandardSources.ReferenceRFStandardSources.rows true).
 { apply List.Forall_forall. move=> r RM Active.
   have Value:=ReferenceRFStandardSources.ReferenceRFStandardSources.active_leaf view true r RM Normal Active. rewrite Field in Value. exact Value. }
 have Root:Store.acc(ReferenceRFStandardSources.ReferenceRFStandardSources.root true)(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5.
 { rewrite Tree. exact(evaluate_zero _ _ Values). }
 have RootType:=ReferenceRFStandardSources.ReferenceRFStandardSources.source_type view true(ReferenceRFStandardSources.ReferenceRFStandardSources.root true)(or_introl Logic.eq_refl).
 have EnabledType:=ReferenceRFStandardSources.ReferenceRFStandardSources.source_type view true(ReferenceRFStandardSources.ReferenceRFStandardSources.enabled true)(or_intror(or_introl Logic.eq_refl)).
 have GateEq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (ReferenceAddPathTypeMembers.type_source_snode_pending _ _ _ (ReferenceRFStandardSources.ReferenceRFStandardSources.gate_member true)).
 have[_ Gate]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ GateEq Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Gate. cbn[LoFirrtl.type_of_fexpr]in Gate.
 rewrite RootType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Root in Gate.
 have GateWord:Store.acc(ReferenceRFStandardSources.ReferenceRFStandardSources.enabled true)(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5.
 { case Guard:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Gate;exact Gate. }
 have OutputEq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (ReferenceAddPathTypeMembers.type_source_snode_pending _ _ _ (ReferenceRFStandardSources.ReferenceRFStandardSources.output_member true)).
 have[_ Output]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ OutputEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Output. rewrite EnabledType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref GateWord in Output.
 exact Output.
Qed.
End Actual.
Theorem same_history_zero_source choices k states tokens stores older inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 extract 24 20(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5 ->
 TE.vtyp 31013%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\Store.acc 31013%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=> History Normal Field.
 have Index:=normal_zero_index view Normal Field.
 have Read:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read data_port view port_member.
 change(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 36247%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Read.
 rewrite Index in Read.
 have Zero:=ReferenceX0DirectHistory.ReferenceX0DirectHistory.actual_view_zero choices k states tokens stores older inputs view History.
 change(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 9763%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Read.
 rewrite Zero in Read.
 have Getter:Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 by exact Read.
 have Typ:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num getter_member.
 have Width:size(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=64 by rewrite Getter size_zeros.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 31013%num(@Eref VarOrder.T 22466%num)ltac:(apply ReferenceMemoryZeroWriteBindings.ReferenceMemoryZeroWriteBindings.member_pending;cbn[ReferenceMemoryZeroWriteBindings.ReferenceMemoryZeroWriteBindings.statements List.In];tauto).
 have[Sink Value]:=ScalarNodeProjection.ScalarNodeProjection.reference_node choices(LoFormalExpr.LoFormalExpr.Cycle k)[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)31013%num 22466%num 64 Typ Width Node.
 rewrite Getter in Value. exact(conj Sink Value).
Qed.
Print Assumptions same_history_zero_source.
End ReferenceMemoryZeroWriteSourceDirect.
