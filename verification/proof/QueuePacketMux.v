From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
Module QueuePacketMux.



Definition test index n := @Eprim_binop VarOrder.T (Bcomp Beq)
 (@Econst VarOrder.T (Fuint (if n < 2 then 1 else 2)) (from_nat (if n < 2 then 1 else 2) n)) (@Eref VarOrder.T index).
Lemma test_value choices phase path site trail te store index n k :
 n < 4 -> k < 4 -> TE.vtyp index te = Fuint 2 -> Store.acc index store = from_nat 2 k ->
 firrtl.LoFormalExpr.LoFormalExpr.formal_value_at choices phase path site trail (test index n) store te = Some [:: n == k].
Proof.
 destruct n as [|[|[|[|n]]]]; destruct k as [|[|[|[|k]]]]; try (cbn; discriminate).
 all: intros _ _ Ty Val; cbn [test firrtl.LoFormalExpr.LoFormalExpr.formal_value_at LoFirrtl.type_of_fexpr]; rewrite Ty Val; reflexivity.
Qed.
Lemma mux_value choices phase path te store sink index n k lhs rhs width :
 n < 4 -> k < 4 -> TE.vtyp index te=Fuint 2 -> Store.acc index store=from_nat 2 k ->
 TE.vtyp lhs te=Fuint width -> TE.vtyp rhs te=Fuint width ->
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink (Emux (test index n) (Eref lhs) (Eref rhs)) ->
 TE.vtyp sink te=Fuint width /\
 Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit (Fuint width) (Store.acc (if n == k then lhs else rhs) store).
Proof.
 intros N K IT IV LT RT [ST [word [Value Sink]]].
 have Cond:=test_value choices phase path (firrtl.LoFormalExpr.LoFormalExpr.NodeBody sink) [::0] te store index n k N K IT IV.
 cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at LoFirrtl.type_of_fexpr] in Value.
 rewrite Cond LT RT in Value.
 cbn [LoFirrtl.type_of_fexpr] in ST, Sink.
 rewrite LT RT in ST, Sink.
 rewrite maxnn in ST, Sink.
 split; first exact ST.
 rewrite Nat.max_id subnn !zext0 in Value.
 destruct (n == k); cbn in Value; inversion Value; subst word; exact Sink.
Qed.
Print Assumptions mux_value.
End QueuePacketMux.
