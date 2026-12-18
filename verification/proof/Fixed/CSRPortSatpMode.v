From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel CheckerRows CheckerSnapshot CSRPortData CSRPortActivity
 CSRPortDecode CSRPortPlainEnable CSRPortWritePolicy CSRPortIssueEnable CSRPortIRQMasks
 EventPortCommit DUTAdd64Cone.
Module CSRPortSatpMode.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortPlainEnable.CSRPortPlainEnable CSRPortIssueEnable.CSRPortIssueEnable.
Definition valid_mode (word:bits) := mode Store.empty word=[::true].
Lemma normal d : valid_mode d -> valid_mode (norm d).
Proof.
 move=> A. unfold valid_mode,mode in A |- *.
 fold norm. by rewrite !twice.
Qed.
Lemma width x y : size (run_binop Band 1 1 x y)= 1.
Proof. unfold run_binop. by rewrite dut_fit_uint_low size_low. Qed.
Lemma blocked a b c d e : is_zero (join a b [::false] [::false] c d e)=true.
Proof.
 unfold join.
 apply CSRPortActivity.CSRPortActivity.disabled.
 apply CSRPortActivity.CSRPortActivity.disabled.
 have L:=width a b. move:L. case:(run_binop Band 1 1 a b)=>[|z [|w t]];try discriminate.
 by destruct z.
Qed.
Lemma opposite x :
 is_zero (run_binop (Bcomp Beq) 12 9 x (literal 9 (from_nat 9 384)))=false ->
 run_binop (Bcomp Bneq) 12 9 x (literal 9 (from_nat 9 384))=[::false].
Proof.
 set y:=literal 9 (from_nat 9 384).
 pose a:=zext (maxn (size x) (size y)-size x) x.
 pose b:=zext (maxn (size x) (size y)-size y) y.
 change (is_zero (C.fit (Fuint 1) [::a==b])=false -> C.fit (Fuint 1) [::a!=b]=[::false]).
 by case:(a==b).
Qed.
Lemma request s word :
 ~~is_zero (run_binop Band 1 1 (decoded_write s word)
  (run_binop (Bcomp Beq) 12 9 (Store.acc 78898%num s) (literal 9 (from_nat 9 384)))) ->
 valid_mode word.
Proof.
 have Len:size (run_binop (Bcomp Beq) 12 9 (Store.acc 78898%num s) (literal 9 (from_nat 9 384)))= 1.
 { unfold run_binop. by rewrite dut_fit_uint_low size_low. }
 have E:size (decoded_write s word)= 1 by apply width.
 rewrite (CSRPortWritePolicy.CSRPortWritePolicy.band _ _ E Len).
 move=> /andP[On At].
 have Eq:nonsatp s=[::false]:=opposite _ (negbTE At).
 have M:size (mode s word)= 1 by apply or_width.
 case H:(is_zero (mode s word)).
 - have B:=EventPortCommit.EventPortCommit.bit_false _ M H.
   rewrite arrange Eq B blocked in On. discriminate.
 - exact (EventPortCommit.EventPortCommit.bit_true _ M H).
Qed.
Theorem active_mode {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 let s:=C.current_values state in
 CSRPortIRQMasks.CSRPortIRQMasks.satp_effects s ->
 active s 79235%num=true -> valid_mode (Store.acc 79234%num s).
Proof.
 move=> s [_ [_ [_ [_ [_ [_ [Value [_ [_ [_ [_ [_ [_ [Strobe _]]]]]]]]]]]]]] On.
 have W:Store.acc 79019%num s=decoded_write s (Store.acc 78921%num s):=proj1 (strobes snap).
 rewrite Value. rewrite /active Strobe W in On. exact (request s _ On).
Qed.
Print Assumptions active_mode.
End CSRPortSatpMode.
