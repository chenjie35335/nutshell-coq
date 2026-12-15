From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require MDUDividerSubtractActual MDUDividerStateGuards MDUDividerShiftDriverBindings MDUDividerRegister44507.
Module MDUDividerShiftDriver.






Definition fields:seq(VarOrder.T*fgtyp):=[::(44507%num,Fuint 129);(44499%num,Fuint 65);(44497%num,Fuint 6)].
Definition types_checked:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with
 Some table=>all(fun field=>TE.find field.1 table==Some field.2)fields|None=>false end.
Lemma types_certificate:types_checked=true.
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
Lemma compute_type:TE.vtyp 44540%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 129.
Proof.
 have[GT _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.equation view 44545%num(@Eprim_binop VarOrder.T(Bcomp Bgeq)(@Eref VarOrder.T 44521%num)(@Eref VarOrder.T 44501%num))ltac:(cbn[MDUDividerDatapathBindings.MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 change(TE.vtyp 44545%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in GT.
 have[Typ _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.equation view 44540%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 44546%num)(@Eref VarOrder.T 44545%num))ltac:(cbn[MDUDividerDatapathBindings.MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Typ. rewrite GT(proj1(NutProof.MDUDividerSubtractActual.MDUDividerSubtractActual.concat_value view))in Typ. exact Typ.
Qed.
Lemma shifted_type:TE.vtyp 44535%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 128.
Proof.
 have Left:=field_type 44499%num(Fuint 65)ltac:(cbn[fields List.In];tauto).
 have Right:=field_type 44497%num(Fuint 6)ltac:(cbn[fields List.In];tauto).
 have[Typ _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.equation view 44535%num(@Eprim_binop VarOrder.T Bdshl(@Eref VarOrder.T 44499%num)(@Eref VarOrder.T 44497%num))ltac:(cbn[MDUDividerDatapathBindings.MDUDividerDatapathBindings.statements List.In];tauto))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Typ. rewrite Left Right in Typ. exact Typ.
Qed.
Lemma mux_value sink guard lhs rhs left_width right_width flag:
 TE.vtyp lhs(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint left_width ->
 TE.vtyp rhs(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint right_width ->
 Store.acc guard(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::flag] ->
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)))NutProof.MDUDividerShiftDriverBindings.MDUDividerShiftDriverBindings.statements ->
 TE.vtyp sink(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint(maxn left_width right_width) /\
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint(maxn left_width right_width))
 (if flag then zext(Nat.max left_width right_width-left_width)(Store.acc lhs(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
 else zext(Nat.max left_width right_width-right_width)(Store.acc rhs(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>LT RT Guard Member.
 have[Typ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _(NutProof.MDUDividerShiftDriverBindings.MDUDividerShiftDriverBindings.pending _ Member))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Typ,Value.
 rewrite LT RT in Typ,Value. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Guard in Value.
 destruct flag;exact(conj Typ Value).
Qed.
Theorem compute_driver:
 Store.acc 44509%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3 ->
 Store.acc 44506%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 129)(Store.acc 44540%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>State.
 have[G1[G2[G3 Rest]]]:=MDUDividerStateGuards.MDUDividerStateGuards.actual_guards view 3 Logic.eq_refl State.
 have[valid[terminal[reset[Input[Term[Reset[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control view 3 Logic.eq_refl State.
 change(Store.acc 44527%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in G1.
 change(Store.acc 44532%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in G2.
 change(Store.acc 44538%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in G3.
 change(Store.acc 44523%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in New.
 have Held:=field_type 44507%num(Fuint 129)ltac:(cbn[fields List.In];tauto).
 have[T1 V1]:=mux_value 44534%num 44538%num 44540%num 44507%num 129 129 true compute_type Held G3 ltac:(cbn[NutProof.MDUDividerShiftDriverBindings.MDUDividerShiftDriverBindings.statements List.In];tauto).
 have[T2 V2]:=mux_value 44526%num 44532%num 44535%num 44534%num 128 129 false shifted_type T1 G2 ltac:(cbn[NutProof.MDUDividerShiftDriverBindings.MDUDividerShiftDriverBindings.statements List.In];tauto).
 have[T3 V3]:=mux_value 44522%num 44527%num 44507%num 44526%num 129 129 false Held T2 G1 ltac:(cbn[NutProof.MDUDividerShiftDriverBindings.MDUDividerShiftDriverBindings.statements List.In];tauto).
 have[T4 V4]:=mux_value 44506%num 44523%num 44507%num 44522%num 129 129 false Held T3 New ltac:(cbn[NutProof.MDUDividerShiftDriverBindings.MDUDividerShiftDriverBindings.statements List.In];tauto).
 change(Store.acc 44534%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 129)(zext 0(Store.acc 44540%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V1.
 change(Store.acc 44526%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 129)(zext 0(Store.acc 44534%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V2.
 change(Store.acc 44522%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 129)(zext 0(Store.acc 44526%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V3.
 change(Store.acc 44506%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 129)(zext 0(Store.acc 44522%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V4.
 by rewrite V4 V3 V2 V1 !zext0 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem shift_driver:
 Store.acc 44509%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2 ->
 Store.acc 44506%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 129)(zext 1(Store.acc 44535%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>State.
 have[G1[G2[G3 Rest]]]:=MDUDividerStateGuards.MDUDividerStateGuards.actual_guards view 2 Logic.eq_refl State.
 have[valid[terminal[reset[Input[Term[Reset[Ready[Out[Next New]]]]]]]]]:=MDUDividerControlActual.MDUDividerControlActual.actual_control view 2 Logic.eq_refl State.
 change(Store.acc 44527%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in G1.
 change(Store.acc 44532%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in G2.
 change(Store.acc 44538%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in G3.
 change(Store.acc 44523%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in New.
 have Held:=field_type 44507%num(Fuint 129)ltac:(cbn[fields List.In];tauto).
 have[T1 V1]:=mux_value 44534%num 44538%num 44540%num 44507%num 129 129 false compute_type Held G3 ltac:(cbn[NutProof.MDUDividerShiftDriverBindings.MDUDividerShiftDriverBindings.statements List.In];tauto).
 have[T2 V2]:=mux_value 44526%num 44532%num 44535%num 44534%num 128 129 true shifted_type T1 G2 ltac:(cbn[NutProof.MDUDividerShiftDriverBindings.MDUDividerShiftDriverBindings.statements List.In];tauto).
 have[T3 V3]:=mux_value 44522%num 44527%num 44507%num 44526%num 129 129 false Held T2 G1 ltac:(cbn[NutProof.MDUDividerShiftDriverBindings.MDUDividerShiftDriverBindings.statements List.In];tauto).
 have[T4 V4]:=mux_value 44506%num 44523%num 44507%num 44522%num 129 129 false Held T3 New ltac:(cbn[NutProof.MDUDividerShiftDriverBindings.MDUDividerShiftDriverBindings.statements List.In];tauto).
 change(Store.acc 44526%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 129)(zext 1(Store.acc 44535%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V2.
 change(Store.acc 44522%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 129)(zext 0(Store.acc 44526%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V3.
 change(Store.acc 44506%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 129)(zext 0(Store.acc 44522%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V4.
 by rewrite V4 V3 V2 !zext0 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem compute_next:
 Store.acc 44509%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3 ->
 Store.acc 44507%num(LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 129)(Store.acc 44540%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>State. by rewrite(MDUDividerRegister44507.MDUDividerRegister44507.actual_next view)(compute_driver State)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. Qed.
Theorem shift_next:
 Store.acc 44509%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2 ->
 Store.acc 44507%num(LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 129)(zext 1(Store.acc 44535%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof. move=>State. by rewrite(MDUDividerRegister44507.MDUDividerRegister44507.actual_next view)(shift_driver State)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. Qed.
End Actual.
Print Assumptions compute_driver.
Print Assumptions shift_driver.
Print Assumptions compute_next.
Print Assumptions shift_next.
End MDUDividerShiftDriver.
