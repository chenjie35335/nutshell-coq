From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
From NutProof Require ImmediatePayloadNodeSemantics.
Module RFJointBits.
Import CSRRead.
Module P:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.
Definition ext h l x := @Eprim_unop VarOrder.T (Uextr h l) (ref x).
Definition sign n b := if ~~is_zero b then ones n else zeros n.
Definition good (te:TE.env) s x n b :=
 TE.vtyp x te=Fuint n /\ Store.acc x s=b /\ size b=n.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma raw x y h l : hit x (ext h l y) -> good te s x (h-l+1) (extract h l (Store.acc y s)).
Proof.
 move=> H. have [A B]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ H)).
 exact (conj A (conj B (size_extract _ _ _))).
Qed.
Lemma slice x y h l n b : hit x (ext h l y) -> good te s y n b ->
 good te s x (h-l+1) (extract h l b).
Proof. move=> H [_ [<- _]]. exact (raw _ _ _ _ H). Qed.
Lemma cat2 x y z n m a b : hit x (bin Bcat (ref y) (ref z)) ->
 good te s y n a -> good te s z m b -> good te s x (n+m) (b++a).
Proof.
 move=> H [Y [V L]] [Z [W K]].
 have [A B]:=P.cat_node _ _ _ _ _ x (ref y) (ref z) n m a b Logic.eq_refl Logic.eq_refl Y Z V W L K (S.nodes snap _ _ (find_member _ H)).
 split;first exact A. split;first exact B. by rewrite size_cat K L addnC.
Qed.
Lemma literal n:C.value (num n (zeros n)) s te=zeros n.
Proof. by rewrite T.value_literal size_zeros subnn zext0. Qed.
Lemma pad x y n m a : hit x (bin Bcat (num n (zeros n)) (ref y)) ->
 good te s y m a -> good te s x (n+m) (a++zeros n).
Proof.
 move=> H [Y [V L]].
 have [A B]:=P.cat_node _ _ _ _ _ x (num n (zeros n)) (ref y) n m (zeros n) a Logic.eq_refl Logic.eq_refl Logic.eq_refl Y (literal n) V (size_zeros _) L (S.nodes snap _ _ (find_member _ H)).
 split;first exact A. split;first exact B. by rewrite size_cat L size_zeros addnC.
Qed.
Lemma shift x y n m a : hit x (bin Bcat (ref y) (num n (zeros n))) ->
 good te s y m a -> good te s x (m+n) (zeros n++a).
Proof.
 move=> H [Y [V L]].
 have [A B]:=P.cat_node _ _ _ _ _ x (ref y) (num n (zeros n)) m n a (zeros n) Logic.eq_refl Logic.eq_refl Y Logic.eq_refl V (literal n) L (size_zeros _) (S.nodes snap _ _ (find_member _ H)).
 split;first exact A. split;first exact B. by rewrite size_cat L size_zeros addnC.
Qed.
Lemma extend x c n m a : hit x (gate (ref c) (num n (ones n)) (num n (zeros n))) ->
 good te s c m a -> good te s x n (sign n a).
Proof.
 move=> H [_ [<- _]].
 have [A B]:=P.literal_mux_node _ _ _ _ _ x c n (ones n) (zeros n) (size_ones _) (size_zeros _) (S.nodes snap _ _ (find_member _ H)).
 split;first exact A. split;first exact B. unfold sign. by case: (~~_);rewrite ?size_ones ?size_zeros.
Qed.
Lemma alias x y n a : hit x (ref y) -> good te s y n a -> good te s x n a.
Proof.
 move=> H [Y [V L]]. have [A B]:=read snap _ _ H Logic.eq_refl.
 rewrite T.value_ref in B. cbn [ref E.type_of_fexpr] in A,B.
 rewrite Y V (T.fit_at_width _ _ L) in B. exact (conj (Logic.eq_trans A Y) (conj B L)).
Qed.
End Run.
Print Assumptions cat2.
Print Assumptions extend.
End RFJointBits.
