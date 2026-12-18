From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import RFPortJointBits CSRPortModeTypes.
Module EventReplaySelectors.
Import CheckerRows.CheckerRows ForwardNodes.CSRRead RFJointBits
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Definition choose (s:Store.t) c (x y:bool):=if is_zero (Store.acc c s) then y else x.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma zero x:hit x (num 1 [::false]) -> good te s x 1 [::false].
Proof.
 move=> H. have [T V]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite /num value_literal in V. exact (conj T (conj V Logic.eq_refl)).
Qed.
Lemma branch x y z w (a b:bool):hit x (gate (ref y) (ref z) (ref w)) ->
 good te s z 1 [::a] ->good te s w 1 [::b] ->
 good te s x 1 [::choose s y a b].
Proof.
 move=> H [Z [A _]] [W [B _]]. have [T V]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite /gate /ref value_mux !value_ref in V.
 cbn [gate ref LoFirrtl.type_of_fexpr] in T,V. rewrite Z W in T V.
 rewrite A B in V. split;first exact T. split;last reflexivity.
 rewrite /choose. case:(is_zero (Store.acc y s)) in V *;exact V.
Qed.
Lemma first x y w (b:bool):hit x (gate (ref y) (num 1 [::true]) (ref w)) ->
 good te s w 1 [::b] ->good te s x 1 [::choose s y true b].
Proof.
 move=> H [W [B _]]. have [T V]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite /gate /ref /num value_mux !value_ref value_literal in V.
 cbn [gate ref num LoFirrtl.type_of_fexpr] in T,V. rewrite W in T V.
 rewrite B in V. split;first exact T. split;last reflexivity.
 rewrite /choose. case:(is_zero (Store.acc y s)) in V *;exact V.
Qed.
Lemma second x y z (a:bool):hit x (gate (ref y) (ref z) (num 1 [::true])) ->
 good te s z 1 [::a] ->good te s x 1 [::choose s y a true].
Proof.
 move=> H [Z [A _]]. have [T V]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite /gate /ref /num value_mux !value_ref value_literal in V.
 cbn [gate ref num LoFirrtl.type_of_fexpr] in T,V. rewrite Z in T V.
 rewrite A in V. split;first exact T. split;last reflexivity.
 rewrite /choose. case:(is_zero (Store.acc y s)) in V *;exact V.
Qed.
End Runtime.
Definition audit:=(@zero,@branch,@first,@second).
Print Assumptions audit.
End EventReplaySelectors.
