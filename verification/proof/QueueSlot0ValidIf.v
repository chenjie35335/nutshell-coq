From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
Module QueueSlot0ValidIf.



Definition index_zero (index:VarOrder.T) := @Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T index).
Lemma index_zero_validif_value choices phase path te store sink index payload width :
 TE.vtyp index te=Fuint 2 -> Store.acc index store=[::false;false] -> TE.vtyp payload te=Fuint width ->
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink (@Evalidif VarOrder.T (index_zero index)(@Eref VarOrder.T payload)) ->
 TE.vtyp sink te=Fuint width /\ Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fuint width)(Store.acc payload store).
Proof.
 move=> IndexType IndexValue PayloadType [SinkType [word [Value Sink]]].
 have Cond : firrtl.LoFormalExpr.LoFormalExpr.formal_value_at choices phase path (firrtl.LoFormalExpr.LoFormalExpr.NodeBody sink) [::0] (index_zero index) store te=Some[::true].
 {cbn [index_zero firrtl.LoFormalExpr.LoFormalExpr.formal_value_at LoFirrtl.type_of_fexpr]. rewrite IndexType IndexValue. reflexivity. }
 have Defined:=firrtl.LoFormalExpr.LoFormalExpr.true_validif_value choices phase path (firrtl.LoFormalExpr.LoFormalExpr.NodeBody sink) [::] (index_zero index) (@Eref VarOrder.T payload) store te [::true] (Store.acc payload store) Cond Logic.eq_refl Logic.eq_refl.
 change (firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase path (firrtl.LoFormalExpr.LoFormalExpr.NodeBody sink) (@Evalidif VarOrder.T (index_zero index)(@Eref VarOrder.T payload)) store te=Some(Store.acc payload store)) in Defined.
 rewrite Defined in Value. have Word:=Some_inj Value.
 cbn[LoFirrtl.type_of_fexpr] in SinkType,Sink. rewrite PayloadType in SinkType,Sink.
 split;first exact SinkType. by rewrite -Word in Sink.
Qed.
Print Assumptions index_zero_validif_value.
End QueueSlot0ValidIf.
