From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets LoExpressionFacts.
From NutProof Require DUTIBFIdleSelection DUTIBFAlignedWords DUTIBFInputTypes ImmediatePayloadNodeSemantics TypeFlowCertificates ReferenceImmediateMuxSemantics IBFExtraTwoInverseStep.
Module IMCWaitingEncodingOutput.
Definition type_frontier:seq(VarOrder.T*fgtyp):=[::(46568%num,Fuint 64);(51406%num,Fuint 3)].
Lemma type_certificate:TypeFlowCertificates.check_type_targets[::51529%num](Fuint 32)(TypeFlowCertificates.propagate_node_types DUTIBFAlignedWords.DUTIBFAlignedWords.nodes(TypeFlowCertificates.frontier_type_table type_frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Definition frontier wait3 tail raw other:=[::(51294%num,(Fuint 2,from_nat 2(if wait3 then 3 else 2)));(51284%num,(Fuint 16,[::true;true]++tail));(51550%num,(Fuint 16,raw));(51529%num,(Fuint 32,other))].
Definition tail_nodes:=[::lo_module_0_stmt_9711;lo_module_0_stmt_9732;lo_module_0_stmt_9733;lo_module_0_stmt_9734].
Definition nodes:=DUTIBFIdleSelection.DUTIBFIdleSelection.nodes++tail_nodes.
Lemma certificate wait3 tail raw other:size tail= 14 ->size raw= 16 ->size other= 32 ->
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51527%num(Fuint 2)(ones 2)(ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier wait3 tail raw other)nodes)=true.
Proof. destruct wait3.
 all:move=>TW RW OW.
 all:do 14 (destruct tail as[|? tail];first discriminate TW).
 all:destruct tail;[|discriminate TW].
 all:do 16 (destruct raw as[|? raw];first discriminate RW).
 all:destruct raw;[|discriminate RW].
 all:do 32 (destruct other as[|? other];first discriminate OW).
 all:destruct other;[|discriminate OW].
 all:vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma aligned_type:TE.vtyp 51529%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32.
Proof.
 apply(TypeFlowCertificates.checked_type_targets_sound type_frontier DUTIBFAlignedWords.DUTIBFAlignedWords.nodes[::51529%num](Fuint 32)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - unfold type_frontier. constructor;first exact(DUTIBFAlignedWords.DUTIBFAlignedWords.field_type view 46568%num(Fuint 64)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto)).
 constructor;first exact(DUTIBFAlignedWords.DUTIBFAlignedWords.field_type view 51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto)). constructor.
 - exact(TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::]_ _ _ (DUTIBFAlignedWords.DUTIBFAlignedWords.equations view)).
 - exact type_certificate.
 - left;reflexivity.
Qed.
Theorem actual_tag:
 Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[:: ~~(Store.acc 51527%num(ActualRegisterLane.ActualRegisterLane.lane_store view)==ones 2)].
Proof.
 have[SourceType SourceValue]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 51527%num 51300%num 1 0(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,6)_ _ Logic.eq_refl Logic.eq_refl).
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 51324%num _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,7)_ _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite SourceType in Value.
 change(Store.acc 51324%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq(Store.acc 51527%num(ActualRegisterLane.ActualRegisterLane.lane_store view))[::true;true]))in Value.
 have Width:size(Store.acc 51527%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite SourceValue size_extract.
 cbn[LoFirrtl.binop_bcmp]in Value. rewrite Width /= !zext0 in Value. exact Value.
Qed.
Theorem actual_waiting_low_bits wait3:
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2(if wait3 then 3 else 2) ->
 low 2(Store.acc 51284%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=ones 2 ->
 size(Store.acc 51284%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 16 ->
 Store.acc 51527%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=ones 2.
Proof.
 move=>State Low SavedWidth.
 have[tail Word]:exists tail,Store.acc 51284%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true;true]++tail.
 { destruct(Store.acc 51284%num(ActualRegisterLane.ActualRegisterLane.lane_store view))as[|a[|b tail]];cbn in Low;try discriminate Low.
   destruct a,b;try discriminate Low. exists tail. reflexivity. }
 have[T16 RawValue]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 51550%num 51537%num 15 0(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(75,109)_ _ Logic.eq_refl Logic.eq_refl).
 have TailWidth:size tail= 14.
 { rewrite Word /= in SavedWidth. exact(f_equal Nat.pred(f_equal Nat.pred SavedWidth)). }
 have RawWidth:size(Store.acc 51550%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 16 by rewrite RawValue size_extract.
 have OtherWidth:=IBFExtraTwoInverseStep.IBFExtraTwoInverseStep.node_size view 51529%num _ (76,3)32 Logic.eq_refl Logic.eq_refl aligned_type.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier wait3 tail(Store.acc 51550%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 51529%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 { unfold frontier. constructor;first exact(conj(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)State).
 constructor;first exact(conj(DUTIBFInputTypes.DUTIBFInputTypes.field_type view 51284%num(Fuint 16)ltac:(cbn[DUTIBFInputTypes.DUTIBFInputTypes.typed_fields List.In];tauto))Word).
 constructor;first exact(conj T16 Logic.eq_refl). constructor;first exact(conj aligned_type Logic.eq_refl). constructor. }
 have Equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
 { unfold nodes. apply List.Forall_app. split;first exact(DUTIBFIdleSelection.DUTIBFIdleSelection.actual_equations view).
 unfold tail_nodes. constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(75,111)_ _ Logic.eq_refl Logic.eq_refl).
 constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,4)_ _ Logic.eq_refl Logic.eq_refl).
 constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,5)_ _ Logic.eq_refl Logic.eq_refl).
 constructor;first exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,6)_ _ Logic.eq_refl Logic.eq_refl). constructor. }
 exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ nodes _ _ _ choices phase[::]_ _ Front Equations(certificate _ _ _ _ TailWidth RawWidth OtherWidth))).
Qed.
End Actual.
End IMCWaitingEncodingOutput.
