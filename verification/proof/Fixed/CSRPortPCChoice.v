From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import ForwardNodes RFPortJointBits RFPortJointFlushLine CSRPortFrontendRoute CSRPortPCFlush.
Module CSRPortPCChoice.
Import CSRRead ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary S.base.
Definition data te s w e b:=
 L.type_of_fexpr e te=Fuint w /\ F.invalid_free e=true /\
 C.fit (Fuint w) (C.value e s te)=C.fit (Fuint w) b.
Definition pick s v (yes no:bits) := if is_zero (Store.acc v s) then no else yes.
Lemma input te s n w:TE.vtyp n te=Fuint w ->data te s w (ref n) (Store.acc n s).
Proof. move=> W. split;first exact W. split;first reflexivity. unfold ref. by rewrite value_ref. Qed.
Lemma literal te s w b:size b=w -> data te s w (num w b) b.
Proof. move=> W. split;first reflexivity. split;first reflexivity. unfold num. by rewrite value_literal W subnn zext0. Qed.
Lemma selected s te w a b c :
 L.type_of_fexpr a te=Fuint w -> L.type_of_fexpr b te=Fuint w ->
 C.value (gate (ref c) a b) s te=pick s c (C.value a s te) (C.value b s te).
Proof.
 move=> A B. unfold gate,ref,pick. rewrite value_mux A B value_ref Nat.max_id subnn !zext0.
 by case:(is_zero _).
Qed.
Section Edge.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma decide x c a b w left right:hit x (gate (ref c) a b) ->
 data te s w a left ->data te s w b right ->data te s w (ref x) (pick s c left right).
Proof.
 move=> X [A [P L0]] [B [Q R0]].
 have Free:F.invalid_free (gate (ref c) a b)=true by cbn [F.invalid_free gate ref];rewrite P Q.
 have [T V]:=read snap _ _ X Free.
 rewrite (selected s te w _ _ _ A B) in V.
 have Width:L.type_of_fexpr (gate (ref c) a b) te=Fuint w.
 { cbn [gate L.type_of_fexpr]. by rewrite A B maxnn. }
 rewrite Width in T V. split;first exact T. split;first reflexivity.
 unfold ref. rewrite value_ref V fitted_twice /pick. by case:(is_zero (Store.acc c s)).
Qed.
End Edge.
Lemma extract te s x w b:data te s w (ref x) b ->
 C.fit (Fuint w) (Store.acc x s)=C.fit (Fuint w) b.
Proof. move=> [_ [_ E]]. unfold ref in E. by rewrite value_ref in E. Qed.
Print Assumptions decide.
End CSRPortPCChoice.
