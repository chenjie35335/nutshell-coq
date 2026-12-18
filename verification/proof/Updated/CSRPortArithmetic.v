From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutUpdated Require Import CSRPortData DUTAdd64Cone CSRZero.
From NutProof Require Import LoExpressionFacts.
Import CSRPortData.CSRPortData.
Module CSRPortArithmetic.
Definition bin b x y := @Eprim_binop VarOrder.T b (Eref x) (Eref y).
Definition mux c x := @Emux VarOrder.T (Eref c) (Eref x) (@Econst VarOrder.T (Fuint 1) [::false]).
Definition complement x := @Eprim_unop VarOrder.T Unot (Eref x).
Definition mask := @Emux VarOrder.T (@Econst VarOrder.T (Fuint 1) [::true])
 (@Econst VarOrder.T (Fuint 64) (ones 64)) (@Econst VarOrder.T (Fuint 64) (zeros 64)).
Definition word te s v x := TE.vtyp v te = Fuint 64 /\ Store.acc v s = x.
Definition union x y := norm (orB x y).
Definition inter x y := norm (andB x y).
Definition invert x := norm (invB x).
Lemma width w : size (norm w) = 64.
Proof. by rewrite /norm dut_fit_uint_low size_low. Qed.
Lemma left_id w : union (zeros 64) (norm w) = norm w.
Proof.
 have H := or0B (norm w). rewrite width in H. by rewrite /union H twice.
Qed.
Lemma right_id w : union (norm w) (zeros 64) = norm w.
Proof.
 have H := orB0 (norm w). rewrite width in H. by rewrite /union H twice.
Qed.
Lemma both : union (zeros 64) (zeros 64) = zeros 64.
Proof. reflexivity. Qed.
Section Facts.
Variables (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (phase:LoFormalExpr.LoFormalExpr.formal_phase) (te:TE.env) (s:Store.t).
Definition node := LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s.
Lemma join n x y a b :
 node n (bin Bor x y) -> word te s x a -> word te s y b -> word te s n (union a b).
Proof.
 move=> E [Tx X] [Ty Y]. have [T A] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E Logic.eq_refl.
 unfold bin in T,A. rewrite value_binary in A. cbn [LoFirrtl.type_of_fexpr] in T,A.
 rewrite Tx Ty in T,A. split; first exact T.
 change (Store.acc n s = norm (orB (zext 0 (Store.acc x s)) (zext 0 (Store.acc y s)))) in A.
 by rewrite !zext0 X Y in A.
Qed.
Lemma meet n x y a b :
 node n (bin Band x y) -> word te s x a -> word te s y b -> word te s n (inter a b).
Proof.
 move=> E [Tx X] [Ty Y]. have [T A] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E Logic.eq_refl.
 unfold bin in T,A. rewrite value_binary in A. cbn [LoFirrtl.type_of_fexpr] in T,A.
 rewrite Tx Ty in T,A. split; first exact T.
 change (Store.acc n s = norm (andB (zext 0 (Store.acc x s)) (zext 0 (Store.acc y s)))) in A.
 by rewrite !zext0 X Y in A.
Qed.
Lemma inverse n x a :
 node n (complement x) -> word te s x a -> word te s n (invert a).
Proof.
 move=> E [Tx X]. have [T A] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E Logic.eq_refl.
 unfold complement in T,A. cbn [LoFirrtl.type_of_fexpr] in T,A.
 rewrite Tx in T,A. split; first exact T.
 change (Store.acc n s = norm (invB (Store.acc x s))) in A. by rewrite X in A.
Qed.
Lemma masked n x y a :
 node n (mux x y) -> word te s y a -> word te s n (choose s x (norm a) (zeros 64)).
Proof.
 move=> E [Ty Y]. have [T A] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E Logic.eq_refl.
 have V : LoCircuit.LoCircuit.value (mux x y) s te = choose s x (Store.acc y s) (zeros 64).
 { unfold LoCircuit.LoCircuit.value,mux. simpl. rewrite Ty. unfold choose,active.
   case: (is_zero (Store.acc x s)); first reflexivity. change (zext 0 (Store.acc y s) = Store.acc y s). by rewrite zext0. }
 rewrite V Y in A. unfold mux in T,A. cbn [LoFirrtl.type_of_fexpr] in T,A.
 rewrite Ty in T,A. split; first exact T. unfold choose in *. by case: (active s x) A.
Qed.
Lemma full n : node n mask -> word te s n (ones 64).
Proof. move=> E. exact (CSRZero.CSRZero.node _ _ _ _ _ _ _ E Logic.eq_refl). Qed.
Lemma retained n x y :
 node n (bin Band x y) -> TE.vtyp x te = Fuint 64 ->
 word te s y (invert (ones 64)) -> word te s n (zeros 64).
Proof.
 move=> E T W. have [Tn A] := meet n x y _ _ E (conj T Logic.eq_refl) W.
 split; first exact Tn.
 change (Store.acc n s = LoCircuit.LoCircuit.fit (Fuint 64) (andB (Store.acc x s) (zeros 64))) in A.
 by rewrite CSRZero.CSRZero.and_zero_aux CSRZero.CSRZero.fit_zero in A.
Qed.
Lemma applied n x y :
 node n (bin Band x y) -> TE.vtyp x te = Fuint 64 -> size (Store.acc x s) = 64 ->
 word te s y (ones 64) -> word te s n (norm (Store.acc x s)).
Proof.
 move=> E T W Y. have [Tn A] := meet n x y _ _ E (conj T Logic.eq_refl) Y.
 have H := andB1 (Store.acc x s). rewrite W in H. split; first exact Tn.
 by rewrite /inter H in A.
Qed.
Lemma node_size n body : node n body -> TE.vtyp n te = Fuint 64 -> size (Store.acc n s) = 64.
Proof.
 move=> [T [w [_ A]]] Ty. rewrite -T Ty in A. rewrite A. exact (width w).
Qed.
End Facts.
End CSRPortArithmetic.
