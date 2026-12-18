From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutUpdated Require Import CSRPortData DUTAdd64Cone CSRZero.
From NutProof Require Import LoExpressionFacts.
Import CSRPortData.CSRPortData.
Module CSRPortDecode.
Definition run_binop op w1 w2 a b :=
 LoCircuit.LoCircuit.fit (LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T op (@Econst VarOrder.T (Fuint w1) [::]) (@Econst VarOrder.T (Fuint w2) [::])) (TE.empty _))
   (LoFirrtl.ebinop_op op (Fuint w1) (Fuint w2) a b).
Definition literal w x := zext (w - size x) x.
Definition testL w width bits x :=
 ~~ is_zero (run_binop (Bcomp Beq) width w (literal width bits) x).
Definition testR w width bits x :=
 ~~ is_zero (run_binop (Bcomp Beq) w width x (literal width bits)).
Definition expand x := run_binop Bcat 59 5 (literal 59 (zeros 59)) x.
Definition opcode x := run_binop Band 32 15 x (literal 15 (from_nat 15 28799)).
Definition immediate x := LoCircuit.LoCircuit.fit (Fuint 5) (extract 19 15 x).
Definition bothHigh a b := ~~ is_zero (run_binop Band 1 1 a [::b]).
Section Facts.
Variables (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (phase:LoFormalExpr.LoFormalExpr.formal_phase) (te:TE.env) (s:Store.t).
Definition node := LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s.
Lemma right v x w width bits op :
 node v (@Eprim_binop VarOrder.T op (Eref x) (@Econst VarOrder.T (Fuint width) bits)) ->
 TE.vtyp x te = Fuint w ->
 Store.acc v s = run_binop op w width (Store.acc x s) (literal width bits).
Proof.
 move=> E T. have [_ V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E Logic.eq_refl.
 rewrite value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. destruct op; cbn [LoFirrtl.type_of_fexpr] in V; rewrite ?T in V; exact V.
Qed.
Lemma left v x w width bits op :
 node v (@Eprim_binop VarOrder.T op (@Econst VarOrder.T (Fuint width) bits) (Eref x)) ->
 TE.vtyp x te = Fuint w ->
 Store.acc v s = run_binop op width w (literal width bits) (Store.acc x s).
Proof.
 move=> E T. have [_ V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E Logic.eq_refl.
 rewrite value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. destruct op; cbn [LoFirrtl.type_of_fexpr] in V; rewrite ?T in V; exact V.
Qed.
Lemma gate v x y :
 node v (@Eprim_binop VarOrder.T Band (Eref x) (Eref y)) ->
 TE.vtyp x te = Fuint 1 -> TE.vtyp y te = Fuint 1 ->
 Store.acc v s = run_binop Band 1 1 (Store.acc x s) (Store.acc y s).
Proof.
 move=> E Tx Ty. have [_ V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E Logic.eq_refl.
 rewrite value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. by rewrite Tx Ty in V.
Qed.
End Facts.
End CSRPortDecode.
