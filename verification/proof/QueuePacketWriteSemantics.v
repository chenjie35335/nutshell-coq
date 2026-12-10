From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone QueuePacketMux.
Module QueuePacketWriteSemantics.
Record lane := {
 reg : VarOrder.T; width : nat; slot : nat; input0 : VarOrder.T; input1 : VarOrder.T;
 arb : VarOrder.T; arb_alias : VarOrder.T; head : VarOrder.T; enq0 : VarOrder.T;
 second_alias : VarOrder.T; second : VarOrder.T; port : VarOrder.T; gate : VarOrder.T;
 zero : VarOrder.T; reset_alias : VarOrder.T
}.
Definition driver p := @Emux VarOrder.T (@Eref VarOrder.T (2%num))
 (@Eref VarOrder.T (reset_alias p)) (@Eref VarOrder.T (gate p)).
Definition nodes p : seq LoCircuit.LoCircuit.stmt := [::
 @Snode VarOrder.T (arb p) (@Emux VarOrder.T (@Eref VarOrder.T (3334%num)) (@Eref VarOrder.T (input0 p)) (@Eref VarOrder.T (input1 p)));
 @Snode VarOrder.T (arb_alias p) (@Eref VarOrder.T (arb p));
 @Snode VarOrder.T (head p) (@Emux VarOrder.T (QueuePacketMux.QueuePacketMux.test (3223%num) (slot p)) (@Eref VarOrder.T (arb_alias p)) (@Eref VarOrder.T (reg p)));
 @Snode VarOrder.T (enq0 p) (@Emux VarOrder.T (@Eref VarOrder.T (3002%num)) (@Eref VarOrder.T (head p)) (@Eref VarOrder.T (reg p)));
 @Snode VarOrder.T (second_alias p) (@Eref VarOrder.T (input1 p));
 @Snode VarOrder.T (second p) (@Emux VarOrder.T (QueuePacketMux.QueuePacketMux.test (2890%num) (slot p)) (@Eref VarOrder.T (second_alias p)) (@Eref VarOrder.T (enq0 p)));
 @Snode VarOrder.T (port p) (@Emux VarOrder.T (@Eref VarOrder.T (2450%num)) (@Eref VarOrder.T (second p)) (@Eref VarOrder.T (enq0 p)));
 @Snode VarOrder.T (gate p) (@Emux VarOrder.T (@Eref VarOrder.T (2225%num)) (@Eref VarOrder.T (port p)) (@Eref VarOrder.T (reg p)));
 @Snode VarOrder.T (zero p) (@Econst VarOrder.T (Fuint (width p)) (from_nat (width p) 0));
 @Snode VarOrder.T (reset_alias p) (@Eref VarOrder.T (zero p))].
Inductive selection := Keep | Zero | Input0 | Input1.
Definition select slot te store :=
 if ~~is_zero (Store.acc (2%num) store) then Zero else
 if is_zero (Store.acc (2225%num) store) then Keep else
 if (~~is_zero (Store.acc (2450%num) store)) &&
    (~~is_zero (LoCircuit.LoCircuit.value (QueuePacketMux.QueuePacketMux.test (2890%num) slot) store te)) then Input1 else
 if (~~is_zero (Store.acc (3002%num) store)) &&
    (~~is_zero (LoCircuit.LoCircuit.value (QueuePacketMux.QueuePacketMux.test (3223%num) slot) store te)) then
    if is_zero (Store.acc (3334%num) store) then Input1 else Input0
 else Keep.
Definition payload p store which := match which with
 | Keep => Store.acc (reg p) store | Zero => from_nat (width p) 0
 | Input0 => Store.acc (input0 p) store | Input1 => Store.acc (input1 p) store end.
Lemma ref_node choices phase path te store sink source w :
 TE.vtyp source te=Fuint w ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink (@Eref VarOrder.T source) ->
 TE.vtyp sink te=Fuint w /\ Store.acc sink store=LoCircuit.LoCircuit.fit (Fuint w) (Store.acc source store).
Proof.
 intros Typ Equation.
 have [T V]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T,V. rewrite Typ in T,V. exact (conj T V).
Qed.
Lemma mux_node choices phase path te store sink cond lhs rhs w :
 TE.vtyp lhs te=Fuint w -> TE.vtyp rhs te=Fuint w -> LoFormalExpr.LoFormalExpr.invalid_free cond=true ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink (@Emux VarOrder.T cond (@Eref VarOrder.T lhs) (@Eref VarOrder.T rhs)) ->
 TE.vtyp sink te=Fuint w /\ Store.acc sink store=LoCircuit.LoCircuit.fit (Fuint w)
 (if is_zero (LoCircuit.LoCircuit.value cond store te) then Store.acc rhs store else Store.acc lhs store).
Proof.
 intros LT RT Free Equation.
 have BodyFree : LoFormalExpr.LoFormalExpr.invalid_free (@Emux VarOrder.T cond (@Eref VarOrder.T lhs) (@Eref VarOrder.T rhs))=true.
 { cbn [LoFormalExpr.LoFormalExpr.invalid_free]. by rewrite Free. }
 have [T V]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation BodyFree.
 cbn [LoFirrtl.type_of_fexpr] in T,V. rewrite LT RT maxnn in T,V.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite LT RT Nat.max_id subnn !zext0 in V.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V.
 split; first exact T. destruct (is_zero (LoCircuit.LoCircuit.value cond store te)); exact V.
Qed.
Lemma zero_node choices phase path te store sink w :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink (@Econst VarOrder.T (Fuint w) (from_nat w 0)) ->
 TE.vtyp sink te=Fuint w /\ Store.acc sink store=LoCircuit.LoCircuit.fit (Fuint w) (from_nat w 0).
Proof.
 intro Equation.
 have [T V]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T,V.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_from_nat subnn zext0 in V.
 exact (conj T V).
Qed.
Theorem write_value choices phase path te store p :
 TE.vtyp (reg p) te=Fuint (width p) ->
 TE.vtyp (input0 p) te=Fuint (width p) -> TE.vtyp (input1 p) te=Fuint (width p) ->
 List.Forall (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_equation choices phase path te store) (nodes p) ->
 LoCircuit.LoCircuit.fit (Fuint (width p)) (LoCircuit.LoCircuit.value (driver p) store te)=
 LoCircuit.LoCircuit.fit (Fuint (width p)) (payload p store (select (slot p) te store)).
Proof.
 intros R I0 I1 Equations.
 inversion Equations as [|? ? E0 S0]. subst.
 inversion S0 as [|? ? E1 S1]. subst.
 inversion S1 as [|? ? E2 S2]. subst.
 inversion S2 as [|? ? E3 S3]. subst.
 inversion S3 as [|? ? E4 S4]. subst.
 inversion S4 as [|? ? E5 S5]. subst.
 inversion S5 as [|? ? E6 S6]. subst.
 inversion S6 as [|? ? E7 S7]. subst.
 inversion S7 as [|? ? E8 S8]. subst.
 inversion S8 as [|? ? E9 S9]. subst.
 have [T0 V0]:=mux_node choices phase path te store _ (@Eref VarOrder.T (3334%num)) _ _ _ I0 I1 Logic.eq_refl E0.
 have [T1 V1]:=ref_node choices phase path te store _ _ _ T0 E1.
 have [T2 V2]:=mux_node choices phase path te store _ (QueuePacketMux.QueuePacketMux.test (3223%num) (slot p)) _ _ _ T1 R Logic.eq_refl E2.
 have [T3 V3]:=mux_node choices phase path te store _ (@Eref VarOrder.T (3002%num)) _ _ _ T2 R Logic.eq_refl E3.
 have [T4 V4]:=ref_node choices phase path te store _ _ _ I1 E4.
 have [T5 V5]:=mux_node choices phase path te store _ (QueuePacketMux.QueuePacketMux.test (2890%num) (slot p)) _ _ _ T4 T3 Logic.eq_refl E5.
 have [T6 V6]:=mux_node choices phase path te store _ (@Eref VarOrder.T (2450%num)) _ _ _ T5 T3 Logic.eq_refl E6.
 have [T7 V7]:=mux_node choices phase path te store _ (@Eref VarOrder.T (2225%num)) _ _ _ T6 R Logic.eq_refl E7.
 have [T8 V8]:=zero_node choices phase path te store _ _ E8.
 have [T9 V9]:=ref_node choices phase path te store _ _ _ T8 E9.
 unfold driver. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux.
 cbn [LoFirrtl.type_of_fexpr]. rewrite T9 T7 Nat.max_id subnn !zext0.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
 rewrite V9 V8 V7 V6 V5 V4 V3 V2 V1 V0.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
 unfold select,payload.
 destruct (is_zero (Store.acc (2%num) store));
 destruct (is_zero (Store.acc (2225%num) store));
 destruct (is_zero (Store.acc (2450%num) store));
 destruct (is_zero (LoCircuit.LoCircuit.value (QueuePacketMux.QueuePacketMux.test (2890%num) (slot p)) store te));
 destruct (is_zero (Store.acc (3002%num) store));
 destruct (is_zero (LoCircuit.LoCircuit.value (QueuePacketMux.QueuePacketMux.test (3223%num) (slot p)) store te));
 destruct (is_zero (Store.acc (3334%num) store));
 cbn -[LoCircuit.LoCircuit.fit]; rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent; reflexivity.
Qed.
Print Assumptions write_value.
End QueuePacketWriteSemantics.
