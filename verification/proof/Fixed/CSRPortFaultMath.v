From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import EventPortVector EventPortReferenceVector CSRPortData.
From NutFixed Require Import CSRPortDecode.
Module CSRPortFaultMath.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortDecode.CSRPortDecode CSRPortData.CSRPortData.
Definition quiet x:=foldr orb false x=false.
Lemma fixed w x:size x=w -> C.fit (Fuint w) x=x.
Proof. move=><-. by rewrite fit_uint_low low_size. Qed.
Lemma cat_quiet a b:quiet (a++b) -> quiet a /\ quiet b.
Proof.
 rewrite /quiet. elim:a=>[|[|] a IH] /=;first by move=> H.
 - discriminate.
 move=> H. exact (IH H).
Qed.
Lemma or_quiet a b:size a=size b -> quiet (orB a b) -> quiet a /\ quiet b.
Proof.
 rewrite /quiet. elim:a b=>[|[|] a IH] [|[|] b] //=.
 all:try discriminate.
 move=> E Q. exact (IH b (Nat.succ_inj _ _ E) Q).
Qed.
Lemma quiet_pack w a b: size a=w -> size b=w ->
 quiet (C.fit (Fuint (w+w)) (b++a)) -> quiet a /\ quiet b.
Proof.
 move=> A B. have Eq:size (b++a)=w+w by rewrite size_cat A B.
 rewrite (fixed _ _ Eq). move=> H. have [L R]:=cat_quiet _ _ H. exact (conj R L).
Qed.
Lemma quiet_merge a b: size a = 16 -> size b = 16 ->
 quiet (run_binop Bor 16 16 a b) -> quiet a /\ quiet b.
Proof.
 move=> A B. change (quiet (C.fit (Fuint 16) (orB (zext 0 a) (zext 0 b))) -> quiet a /\ quiet b).
 have Len:size (orB a b) = 16 by rewrite size_orB A B.
 rewrite !zext0 (fixed _ _ Len). exact (or_quiet a b (Logic.eq_trans A (Logic.eq_sym B))).
Qed.
Lemma clear x:size x = 1 -> quiet x -> x=[::false].
Proof. by destruct x as [|[|][|u us]]. Qed.
Lemma drop x:size x = 1 -> quiet (C.fit (Fuint 1) x) -> quiet x.
Proof. move=> A. by rewrite (fixed _ _ A). Qed.
Lemma masked x:size x = 1 -> run_binop Band 1 1 [::false] x=[::false].
Proof. by destruct x as [|[|][|u us]]. Qed.
Print Assumptions quiet_merge.
End CSRPortFaultMath.
