From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath.
From NutFixed Require Import CSRPortOpcode CSRPortPriority.
From NutFixed Require Import CSRPortDecoderTable CSRPortCommandPriority.
From NutFixed Require Import CSRPortCommandTable CSRPortCommandInverse CSRPortAtomInverse CSRPortDecoderPaths CSRPortDecoderOverride DUTAdd64Cone.
Module CSRPortCommandWords.
Import CheckerRows.CheckerRows CSRPortPriority.CSRPortPriority CSRPortDecoderTable.CSRPortDecoderTable.
Import CSRPortCommandTable.CSRPortCommandTable.
Lemma zero_test p:
 CSRPortCommandPriority.CSRPortCommandPriority.evaluate (bits_mask Call) (zeros 64) (bottom p Kind) (program p Kind)=Some (zeros 4).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma small n word mask tag : n<=64 -> low n mask=ones n ->
 tag=low 64 (andB word mask) -> low n word = low n tag.
Proof. move=> Len Mask ->. by rewrite (low_low _ Len) (CSRPortAtomInverse.CSRPortAtomInverse.keep _ _ _ Mask). Qed.
Definition classified w :=
 (exists c,compact c=false /\ low 32 w=bits32 c) \/ low 16 w=from_nat 12 2 ++ from_nat 4 9.
Lemma decode w : CSRPortCommandInverse.CSRPortCommandInverse.decoded w ->
 classified w \/ zeros 64=low 64 (andB w (bits_mask Call)).
Proof.
 move=> [k [[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]] E]].
 - right. exact E.
 - left;left. exists Call. split;first reflexivity.
   exact (small 32 w (bits_mask Call) (encoded Call) Logic.eq_refl Logic.eq_refl E).
 - left;left. exists Break. split;first reflexivity.
   exact (small 32 w (bits_mask Break) (encoded Break) Logic.eq_refl Logic.eq_refl E).
 - left;left. exists Sret. split;first reflexivity.
   exact (small 32 w (bits_mask Sret) (encoded Sret) Logic.eq_refl Logic.eq_refl E).
 - left;left. exists Mret. split;first reflexivity.
   exact (small 32 w (bits_mask Mret) (encoded Mret) Logic.eq_refl Logic.eq_refl E).
 - left;right. exact (small 16 w (bits_mask CompactBreak) (encoded CompactBreak) Logic.eq_refl Logic.eq_refl E).
Qed.
Lemma root_kind p:root (bottom p Kind) (program p Kind)=CSRPortDecoderOverride.CSRPortDecoderOverride.kbase p.
Proof. by destruct p. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp program bottom positions.
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma base p:zeros 64=low 64 (andB (Store.acc (src p) s) (bits_mask Call)) ->
 Store.acc (root (bottom p Kind) (program p Kind)) s=zeros 4.
Proof.
 move=> H.
 refine (CSRPortCommandPriority.CSRPortCommandPriority.priority (bits_mask Call) (widths Call)
  choices phase _ te (src p) (bottom p Kind) (wire snap _ _ (wires p)) (program p Kind) _ _ _ H (zero_test p)).
 move=> d e M. exact (S.nodes snap _ _ (member _ _ _ M)).
Qed.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortDecoderOverride.CSRPortDecoderOverride.
Theorem candidates p:CSRPortCommandInverse.CSRPortCommandInverse.decoded (Store.acc (src p) s) ->
 classified (Store.acc (src p) s) \/ Store.acc (kind p) s=zeros 4.
Proof.
 move=> D. case:(decode _ D)=> [Good|Zero];first by left.
 right. have K:Store.acc (kbase p) s=zeros 4.
 { have Eq:root (bottom p Kind) (program p Kind)=kbase p.
   { exact (root_kind p). }
   by rewrite -Eq;exact (base p Zero). }
 have TK : TE.vtyp (kbase p) te = Fuint 4 by destruct p;apply (CSRPortDecoderPaths.CSRPortDecoderPaths.widths snap);reflexivity.
 have [T0 E0] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortDecoderOverride.CSRPortDecoderOverride.member p (@Snode VarOrder.T (kind p) (@Emux VarOrder.T (ref (kctl p)) zero (ref (kbase p)))) ltac:(by left))) Logic.eq_refl.
 unfold ref,zero in E0. rewrite value_mux !value_ref value_literal in E0. cbn [L.type_of_fexpr] in E0.
 rewrite TK K in E0. rewrite E0. by case:(~~is_zero (Store.acc (kctl p) s)).
Qed.
End Snapshot.
Print Assumptions candidates.
End CSRPortCommandWords.
