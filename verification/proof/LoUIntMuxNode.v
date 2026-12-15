From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone.
Lemma uint64_mux_node_value choices phase path te store sink cond left right control :
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Emux VarOrder.T cond (@Eref VarOrder.T left) (@Eref VarOrder.T right)) ->
 firrtl.LoFormalExpr.LoFormalExpr.formal_value_at choices phase path (firrtl.LoFormalExpr.LoFormalExpr.NodeBody sink) [::0%nat] cond store te = Some control ->
 TE.vtyp left te = Fuint 64 -> TE.vtyp right te = Fuint 64 ->
 Store.acc sink store = DAC.fit (Fuint 64)
 (if ~~ is_zero control then Store.acc left store else Store.acc right store).
Proof.
 move=> [_ [word [Value Sink]]] Condition LeftType RightType.
 cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
 rewrite Condition LeftType RightType in Value.
 change (Some (if ~~ is_zero control then zext 0 (Store.acc left store)
 else zext 0 (Store.acc right store)) = Some word) in Value.
 rewrite !zext0 in Value. have Equal := Some_inj Value. subst word.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
Qed.
Print Assumptions uint64_mux_node_value.
