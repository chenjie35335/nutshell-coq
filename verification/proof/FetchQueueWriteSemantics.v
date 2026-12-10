From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require QueuePacketWriteSemantics QueuePacketMux ParameterizedRFTransitionCone.
Module FetchQueueWriteSemantics.
Record lane := {reg:VarOrder.T;width:nat;slot:nat;input:VarOrder.T;alias:VarOrder.T;selected:VarOrder.T;gate:VarOrder.T;zero:VarOrder.T;reset_alias:VarOrder.T}.
Definition driver p := @Emux VarOrder.T(@Eref VarOrder.T 46399%num)(@Eref VarOrder.T(reset_alias p))(@Eref VarOrder.T(gate p)).
Definition nodes p : seq LoCircuit.LoCircuit.stmt := [::
 @Snode VarOrder.T(alias p)(@Eref VarOrder.T(input p));
 @Snode VarOrder.T(selected p)(@Emux VarOrder.T(QueuePacketMux.QueuePacketMux.test 47263%num(slot p))(@Eref VarOrder.T(alias p))(@Eref VarOrder.T(reg p)));
 @Snode VarOrder.T(gate p)(@Emux VarOrder.T(@Eref VarOrder.T 48096%num)(@Eref VarOrder.T(selected p))(@Eref VarOrder.T(reg p)));
 @Snode VarOrder.T(zero p)(@Econst VarOrder.T(Fuint(width p))(from_nat(width p)0));
 @Snode VarOrder.T(reset_alias p)(@Eref VarOrder.T(zero p))].
Theorem write_value choices phase path te store p head enq reset :
 slot p<4 ->head<4 ->TE.vtyp 47263%num te=Fuint 2 ->Store.acc 47263%num store=from_nat 2 head ->
 TE.vtyp(reg p)te=Fuint(width p) ->TE.vtyp(input p)te=Fuint(width p) ->
 Store.acc 48096%num store=[::enq] ->Store.acc 46399%num store=[::reset] ->
 List.Forall(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_equation choices phase path te store)(nodes p) ->
 LoCircuit.LoCircuit.fit(Fuint(width p))(LoCircuit.LoCircuit.value(driver p)store te)=
 LoCircuit.LoCircuit.fit(Fuint(width p))(if reset then from_nat(width p)0 else if enq&&(slot p==head)then Store.acc(input p)store else Store.acc(reg p)store).
Proof. intros Slot Head IndexType Index Reg Input Enqueue Reset Equations.
 inversion Equations as[|? ? E0 Rest0]. subst.
 inversion Rest0 as[|? ? E1 Rest1]. subst.
 inversion Rest1 as[|? ? E2 Rest2]. subst.
 inversion Rest2 as[|? ? E3 Rest3]. subst.
 inversion Rest3 as[|? ? E4 Rest4]. subst.
 have [T0 V0]:=QueuePacketWriteSemantics.QueuePacketWriteSemantics.ref_node choices phase path te store _ _ _ Input E0.
 have [T1 V1]:=QueuePacketMux.QueuePacketMux.mux_value choices phase path te store _ 47263%num(slot p)head _ _ _ Slot Head IndexType Index T0 Reg E1.
 have [T2 V2]:=QueuePacketWriteSemantics.QueuePacketWriteSemantics.mux_node choices phase path te store _ (@Eref VarOrder.T 48096%num) _ _ _ T1 Reg(erefl true)E2.
 have [T3 V3]:=QueuePacketWriteSemantics.QueuePacketWriteSemantics.zero_node choices phase path te store _ _ E3.
 have [T4 V4]:=QueuePacketWriteSemantics.QueuePacketWriteSemantics.ref_node choices phase path te store _ _ _ T3 E4.
 unfold driver. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux.
 cbn[LoFirrtl.type_of_fexpr]. rewrite T4 T2 Nat.max_id subnn !zext0 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
 rewrite V4 V3 V2 V1 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Enqueue Reset.
 destruct reset,enq;destruct(slot p==head);cbn -[LoCircuit.LoCircuit.fit];rewrite ?V0 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent;reflexivity.
Qed.
Print Assumptions write_value.
End FetchQueueWriteSemantics.
