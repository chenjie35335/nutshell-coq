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
From Coq Require Import PeanoNat.
From NutFixed Require Import RFPortJointBits.
Module CSRPortPCBitsMux.
Import CSRRead RFJointBits.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma both x c i j n a b: hit x (gate (ref c) (ref i) (ref j)) ->
 good te s i n a ->good te s j n b ->
 good te s x n (if ~~is_zero (Store.acc c s) then a else b).
Proof.
 move=> H [I [A M]] [J [B N]].
 have [U V]:=read snap _ _ H Logic.eq_refl.
 rewrite /gate /ref T.value_mux !T.value_ref in V.
 cbn [gate ref E.type_of_fexpr] in U. cbn [E.type_of_fexpr] in V.
 rewrite I J in U V.
 change (TE.vtyp x te=Fuint (maxn n n)) in U.
 change (Store.acc x s=C.fit (Fuint (maxn n n))
   (if ~~is_zero (Store.acc c s) then zext (Nat.max n n-n) (Store.acc i s)
    else zext (Nat.max n n-n) (Store.acc j s))) in V.
 rewrite maxnn in U V. rewrite Nat.max_id subnn !zext0 A B in V.
 split;first exact U. rewrite V. case:(~~is_zero (Store.acc c s)).
 - by rewrite (T.fit_at_width _ _ M).
 by rewrite (T.fit_at_width _ _ N).
Qed.
Lemma leaf_gate x c i n a:hit x (gate (ref c) (ref i) (num n (zeros n))) ->
 good te s i n a ->
 good te s x n (if ~~is_zero (Store.acc c s) then a else zeros n).
Proof.
 move=> H [I [A M]].
 have [U V]:=read snap _ _ H Logic.eq_refl.
 rewrite /gate T.value_mux /ref !T.value_ref T.value_literal size_zeros subnn zext0 in V.
 cbn [gate ref num E.type_of_fexpr] in U. cbn [num E.type_of_fexpr] in V.
 rewrite I in U V.
 change (TE.vtyp x te=Fuint (maxn n n)) in U.
 change (Store.acc x s=C.fit (Fuint (maxn n n))
   (if ~~is_zero (Store.acc c s) then zext (Nat.max n n-n) (Store.acc i s)
    else zext (Nat.max n n-n) (zeros n))) in V.
 rewrite maxnn in U V. rewrite Nat.max_id subnn !zext0 A in V.
 split;first exact U. rewrite V. case:(~~is_zero (Store.acc c s)).
 - by rewrite (T.fit_at_width _ _ M).
 by rewrite (T.fit_at_width _ _ (size_zeros n)) size_zeros.
Qed.
End Run.
Print Assumptions both.
Print Assumptions leaf_gate.
End CSRPortPCBitsMux.
