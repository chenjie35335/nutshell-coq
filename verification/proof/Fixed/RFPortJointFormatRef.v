From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCRegisterCapture CSRTypePath.
Import PCRegisterCapture.PCRegisterCapture.
From Coq Require Import PeanoNat.
From NutFixed Require Import RFPortJointImmWidths ForwardNodes.
From NutFixed Require Import RFPortJointImmRoutes RFPortJointImmValue RFPortJointFormat RFPortJointBitsRef.
Module RFJointFormatRef.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes CSRRead RFJointImmediate.
Module Y:=RFJointFormat.
Module B:=RFJointBitsRef.
Fixpoint sink x rows:=match rows with [::]=>x|a::tail=>sink (rest a) tail end.
Definition source s rows last := if selected s rows is Some z then z else (64,last).
Definition arm_at s w x := enabled s 11610%num=true /\ source s wide 74969%num=(w,x).
Lemma endpoint:sink 74840%num wide=74969%num.
Proof. reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table X.required.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Local Notation word:=(Store.acc 19145%num s).
Lemma flow x rows w y: route 64 x rows -> source s rows (sink x rows)=(w,y) ->
 low 64 (Store.acc x s)=low 64 (zext (64-w) (Store.acc y s)).
Proof.
 elim:rows x=> [|a tail IH] x.
 - move=> _ L. change ((64,x)=(w,y)) in L. injection L as W Y0. by rewrite -W -Y0 subnn zext0.
 cbn [route]. move/andP=> [/andP [/eqP -> Check] Rest].
 rewrite (branch_value snap _ _ Check). unfold source. cbn [sink selected].
 case:(enabled s (test a));last exact (IH _ Rest).
 move=> E. injection E as X1 Y1. by rewrite X1 Y1.
Qed.
Lemma selected_value w v: arm_at s w v ->
 Store.acc 52564%num s=low 64 (zext (64-w) (Store.acc v s)).
Proof.
 move=> [Live Sel]. have [L M]:=andP link2.
 have [_ [_ [B1 B2]]]:=RFJointImmValue.lens.
 have [_ V]:=read snap _ _ L Logic.eq_refl.
 have [_ U]:=read snap _ _ M Logic.eq_refl.
 rewrite /gate /ref /num T.value_mux !T.value_ref in U.
 rewrite /ref T.value_ref in V.
 cbn [E.type_of_fexpr] in V,U.
 rewrite (X.widths snap _ _ B1) in V.
 rewrite (X.widths snap _ _ B2) in U. unfold enabled in Live. rewrite Live in U.
 change (Store.acc 74839%num s=C.fit (Fuint 64) (zext 0 (Store.acc 74840%num s))) in U.
 rewrite zext0 in U. rewrite V U !T.fit_uint_low (low_low _ (leqnn 64)).
 rewrite -endpoint in Sel. exact (flow _ _ _ _ wide_ok Sel).
Qed.
Lemma chosen v : arm_at s 64 v -> Store.acc 52564%num s=low 64 (Store.acc v s).
Proof. by move=> H;rewrite (selected_value _ _ H) subnn zext0. Qed.
Lemma six v : arm_at s 6 v -> size (Store.acc v s)=6 ->
 low 6 (Store.acc 52564%num s)=Store.acc v s.
Proof.
 move=> H Len. rewrite (selected_value _ _ H) (low_low _ (Logic.eq_refl true:6<=64)).
 have E:=@low_zext (64-6) (Store.acc v s). by rewrite Len in E.
Qed.
Lemma f74864: size word=32 -> arm_at s 64 74864%num -> Store.acc 52564%num s=Y.value Y.CI word.
Proof.
 move=> Size H. have [_ [V L]]:=B.payload74864 snap.
 rewrite (chosen _ H) V -T.fit_uint_low (T.fit_at_width _ _ L).
 exact (Y.aligned74864 _ Size).
Qed.
Lemma f74874: size word=32 -> arm_at s 64 74874%num -> Store.acc 52564%num s=Y.value Y.LI word.
Proof.
 move=> Size H. have [_ [V L]]:=B.payload74874 snap.
 rewrite (chosen _ H) V -T.fit_uint_low (T.fit_at_width _ _ L).
 exact (Y.aligned74874 _ Size).
Qed.
Lemma f74882: size word=32 -> arm_at s 64 74882%num -> Store.acc 52564%num s=Y.value Y.LI word.
Proof.
 move=> Size H. have [_ [V L]]:=B.payload74882 snap.
 rewrite (chosen _ H) V -T.fit_uint_low (T.fit_at_width _ _ L).
 exact (Y.aligned74882 _ Size).
Qed.
Lemma f55636: size word=32 -> Store.acc 55636%num s=Y.value Y.SP4 word.
Proof.
 move=> Size. have [_ [V L]]:=B.payload55636 snap.
 rewrite V.
 exact (Y.aligned55636 _ Size).
Qed.
Lemma f55675: size word=32 -> Store.acc 55675%num s=Y.value Y.SP word.
Proof.
 move=> Size. have [_ [V L]]:=B.payload55675 snap.
 rewrite V.
 exact (Y.aligned55675 _ Size).
Qed.
Lemma f55809: size word=32 -> Store.acc 55809%num s=Y.value Y.CI word.
Proof.
 move=> Size. have [_ [V L]]:=B.payload55809 snap.
 rewrite V.
 exact (Y.aligned55809 _ Size).
Qed.
Lemma f74894: size word=32 -> arm_at s 64 74894%num -> Store.acc 52564%num s=Y.value Y.LW word.
Proof.
 move=> Size H. have [_ [V L]]:=B.payload74894 snap.
 rewrite (chosen _ H) V -T.fit_uint_low (T.fit_at_width _ _ L).
 exact (Y.aligned74894 _ Size).
Qed.
Lemma f74898: size word=32 -> arm_at s 64 74898%num -> Store.acc 52564%num s=Y.value Y.LWSP word.
Proof.
 move=> Size H. have [_ [V L]]:=B.payload74898 snap.
 rewrite (chosen _ H) V -T.fit_uint_low (T.fit_at_width _ _ L).
 exact (Y.aligned74898 _ Size).
Qed.
Lemma f74876: size word=32 -> arm_at s 6 74876%num ->
 low 6 (Store.acc 52564%num s)=low 6 (Y.value Y.LI word).
Proof.
 move=> Size H. have [_ [V L]]:=B.payload74876 snap.
 rewrite (six _ H ltac:(by rewrite V)) V. exact (Y.aligned74876 _ Size).
Qed.
Lemma f74878: size word=32 -> arm_at s 6 74878%num ->
 low 6 (Store.acc 52564%num s)=low 6 (Y.value Y.LI word).
Proof.
 move=> Size H. have [_ [V L]]:=B.payload74878 snap.
 rewrite (six _ H ltac:(by rewrite V)) V. exact (Y.aligned74876 _ Size).
Qed.
Lemma f74880: size word=32 -> arm_at s 6 74880%num ->
 low 6 (Store.acc 52564%num s)=low 6 (Y.value Y.LI word).
Proof.
 move=> Size H. have [_ [V L]]:=B.payload74880 snap.
 rewrite (six _ H ltac:(by rewrite V)) V. exact (Y.aligned74876 _ Size).
Qed.
End Run.
Print Assumptions selected_value.
Print Assumptions f74880.
End RFJointFormatRef.
