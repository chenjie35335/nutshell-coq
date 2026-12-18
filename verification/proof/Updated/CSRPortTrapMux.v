From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutUpdated Require Import CSRPortData.
From NutUpdated Require Import CSRZero CSRPortData CSRPortWindow.
Import CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData.
Module CSRPortTrapMux.
Definition zero := @Econst VarOrder.T (Fuint 1) [::false].
Section Mux.
Variables (choices : LoFormalExpr.LoFormalExpr.invalid_choices) (phase:LoFormalExpr.LoFormalExpr.formal_phase)
 (te:TE.env) (s:Store.t).
Definition node := LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s.
Lemma zero_left v c y b :
 node v (@Emux VarOrder.T (Eref c) zero (Eref y)) ->
 wire te s y b -> wire te s v (choose s c (zeros 64) b).
Proof.
 move=> E [Ty Y]. have [T A] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E Logic.eq_refl.
 unfold zero in T,A. cbn [LoFirrtl.type_of_fexpr] in T. rewrite Ty in T. split; first exact T.
 unfold LoCircuit.LoCircuit.value in A. simpl in A. rewrite Ty Y in A.
 unfold choose,active. case C:(is_zero (Store.acc c s)); rewrite C in A; last exact A.
 change (Store.acc v s = norm (zext 0 (norm b))) in A. rewrite zext0 twice in A. exact A.
Qed.
Lemma zero_right v c x a :
 node v (@Emux VarOrder.T (Eref c) (Eref x) zero) ->
 wire te s x a -> wire te s v (choose s c a (zeros 64)).
Proof.
 move=> E [Tx X]. have [T A] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E Logic.eq_refl.
 unfold zero in T,A. cbn [LoFirrtl.type_of_fexpr] in T. rewrite Tx in T. split; first exact T.
 unfold LoCircuit.LoCircuit.value in A. simpl in A. rewrite Tx X in A.
 unfold choose,active. case C:(is_zero (Store.acc c s)); rewrite C in A; first exact A.
 change (Store.acc v s = norm (zext 0 (norm a))) in A. rewrite zext0 twice in A. exact A.
Qed.
End Mux.
Lemma status_mux te s y b : wire te s y b ->
 norm (LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T (76030%num))
 (@Econst VarOrder.T (Fuint 13) (zeros 11 ++ [::true;true])) (Eref y)) s te) =
 (if reset s then norm ((zeros 11 ++ [::true;true]) ++ zeros 51) else norm b).
Proof.
 move=> [Ty Y]. unfold LoCircuit.LoCircuit.value. simpl. rewrite Ty Y.
 unfold reset,active. case: (is_zero (Store.acc (76030%num) s)); last reflexivity.
 rewrite !subnn !zext0. exact (twice _).
Qed.
Print Assumptions status_mux.
End CSRPortTrapMux.
