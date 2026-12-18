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
From NutFixed Require Import RFPortJointBits.
Module RFJointDestBits.
Import CSRRead RFJointBits.
Definition alt w (o:option id) := if o is Some x then ref x else num w (zeros w).
Definition port te s w o b := if o is Some x then good te s x w b else b=zeros w.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma empty w :port te s w None (zeros w).
Proof. reflexivity. Qed.
Lemma tail w o b:port te s w o b ->
 E.type_of_fexpr (alt w o) te=Fuint w /\ C.value (alt w o) s te=b /\ size b=w.
Proof.
 destruct o as [x|].
 - move=> [A [B L]]. split;first exact A. split;last exact L. change (C.value (ref x) s te=b). by rewrite /ref T.value_ref.
 - move=> ->. split;first reflexivity. split;last exact (size_zeros w). by rewrite /alt /num T.value_literal size_zeros subnn zext0.
Qed.
Lemma choose w x c y o a b :
 hit x (gate (ref c) (ref y) (alt w o)) ->
 good te s y w a -> port te s w o b ->
 good te s x w (if enabled s c then a else b).
Proof.
 move=> H [Y [U M]] Rest. have [A [B L]]:=tail _ _ _ Rest.
 have Free:T.F.invalid_free (gate (ref c) (ref y) (alt w o))=true by case:o H Rest A B.
 have [Ty V]:=read snap _ _ H Free.
 rewrite -Ty /gate T.value_mux !T.value_ref in V.
 unfold gate in Ty.
 change (TE.vtyp x te = match TE.vtyp y te, E.type_of_fexpr (alt w o) te with
 | Fuint i,Fuint j=>Fuint(maxn i j)|Fsint i,Fsint j=>Fsint(maxn i j)|_,_=>TE.deftyp end) in Ty.
 rewrite Y A maxnn in Ty. split;first exact Ty.
 change (E.type_of_fexpr (ref y) te=Fuint w) in Y.
 rewrite Ty Y A U B in V.

 change (Store.acc x s=C.fit (Fuint w)
   (if enabled s c then zext (Nat.max w w-w) a else zext (Nat.max w w-w) b)) in V.
 rewrite Nat.max_id subnn !zext0 in V.
 case D:(enabled s c); rewrite D in V.
 - exact (conj (Logic.eq_trans V (T.fit_at_width _ _ M)) M).
 - exact (conj (Logic.eq_trans V (T.fit_at_width _ _ L)) L).
Qed.
Lemma prime x :
 hit x (bin Bcat (num 2 [::true;false]) (ref 52249%num)) ->
 forall b,good te s 52249%num 3 b -> good te s x 5 (b++[::true;false]).
Proof.
 move=> H b [Y [V L]].
 have [A B]:=P.cat_node _ _ _ _ _ x (num 2 [::true;false]) (ref 52249%num) 2 3 [::true;false] b
 Logic.eq_refl Logic.eq_refl Logic.eq_refl Y Logic.eq_refl V Logic.eq_refl L (S.nodes snap _ _ (find_member _ H)).
 split;first exact A. split;first exact B. by rewrite size_cat L.
Qed.
End Run.
Print Assumptions choose.
Print Assumptions prime.
End RFJointDestBits.
