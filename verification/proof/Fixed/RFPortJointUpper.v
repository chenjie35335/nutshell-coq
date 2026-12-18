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
From NutProof Require Import DUTImmediatePayloadFormats.
From NutFixed Require Import RFPortJointBits RFPortCSRFormat.
From NutFixed Require Import RFPortJointBitsDUT.
Module RFJointUpper.
Import CSRRead RFJointBits.
Definition valid :=
 hit 74984%num (ext 31 12 19145%num) &&
 hit 74985%num (ext 31 12 19145%num) &&
 hit 74983%num (gate (ref 65445%num) (ref 74985%num) (num 20 (zeros 20))) &&
 hit 74982%num (gate (ref 65339%num) (ref 74984%num) (ref 74983%num)) &&
 hit 74981%num (gate (ref 11610%num) (ref 74982%num) (num 20 (zeros 20))) &&
 hit 74976%num (ref 74981%num).
Lemma wires:valid.
Proof. vm_compute. reflexivity. Qed.
Definition checks x y z a b:=hit y (bin Bcat (ref 74976%num) (num 12 (zeros 12))) &&
 hit b (ext 31 31 y) && hit a (ext 0 0 b) &&
 hit z (gate (ref a) (num 32 (ones 32)) (num 32 (zeros 32))) &&
 hit x (bin Bcat (ref z) (ref y)).
Lemma first:checks 74970%num 74977%num 74978%num 74979%num 74980%num.
Proof. vm_compute. reflexivity. Qed.
Lemma last:checks 74971%num 74972%num 74973%num 74974%num 74975%num.
Proof. vm_compute. reflexivity. Qed.
Lemma end_ok:hit 74969%num (gate (ref 65445%num) (ref 74971%num) (num 64 (zeros 64))).
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Local Notation imm:=(extract 31 12 (Store.acc 19145%num s)).
Definition active st:=enabled st 11610%num=true /\
 (enabled st 65339%num || enabled st 65445%num)=true.
Lemma upper:active s -> good te s 74976%num 20 imm.
Proof.
 move=> [Live Selected].
 have /andP [/andP [/andP [/andP [/andP [A B] C1] D] E1] F1]:=wires.
 have [T1 [V1 _]]:=raw snap _ _ _ _ A. have [T2 [V2 _]]:=raw snap _ _ _ _ B.
 have [T3 V3]:=read snap _ _ C1 Logic.eq_refl.
 have [T4 V4]:=read snap _ _ D Logic.eq_refl.
 have [T5 V5]:=read snap _ _ E1 Logic.eq_refl.
 rewrite /gate T.value_mux !T.value_ref in V3. rewrite /gate T.value_mux !T.value_ref in V4. rewrite /gate T.value_mux !T.value_ref in V5.
 cbn [gate ref E.type_of_fexpr num] in T3,V3,T4,V4,T5,V5.
 rewrite T2 in T3,V3. rewrite T1 T3 in T4,V4. rewrite T4 in T5,V5.
 apply (alias snap _ _ _ _ F1). split;first exact T5. split;last by rewrite size_extract.
 change (Store.acc 74983%num s=C.fit (Fuint 20)
  (if enabled s 65445%num then zext 0 (Store.acc 74985%num s) else zext 0 (C.value (num 20 (zeros 20)) s te))) in V3.
 change (Store.acc 74982%num s=C.fit (Fuint 20)
  (if enabled s 65339%num then zext 0 (Store.acc 74984%num s) else zext 0 (Store.acc 74983%num s))) in V4.
 change (Store.acc 74981%num s=C.fit (Fuint 20)
  (if enabled s 11610%num then zext 0 (Store.acc 74982%num s) else zext 0 (C.value (num 20 (zeros 20)) s te))) in V5.
 rewrite Live V4 V3 V1 V2 !zext0 in V5.
 have H:C.fit (Fuint 20) imm=imm:=T.fit_at_width _ _ (size_extract 31 12 (Store.acc 19145%num s)).
 case:(enabled s 65339%num) in Selected,V5;case:(enabled s 65445%num) in Selected,V5;try discriminate Selected;by rewrite V5 !H.
Qed.
Lemma payload x y z a b : active s -> checks x y z a b ->
 good te s x 64 (RFJointBitsDUT.IF.normal_u (Store.acc 19145%num s)).
Proof.
 move=> Live /andP [/andP [/andP [/andP [H I] J] K] L].
 have V:=shift snap _ _ _ _ _ H (upper Live).
 have W:=slice snap _ _ _ _ _ _ I V.
 have X:=slice snap _ _ _ _ _ _ J W.
 have Y:=extend snap _ _ _ _ _ K X.
 rewrite -RFJointBitsDUT.format85671. exact (cat2 snap _ _ _ _ _ _ _ L Y V).
Qed.
Lemma tail : active s -> enabled s 65445%num=true ->
 Store.acc 74969%num s=RFJointBitsDUT.IF.normal_u (Store.acc 19145%num s).
Proof.
 move=> Live Enabled. have [Ty [V Len]]:=payload _ _ _ _ _ Live last.
 have [_ W]:=read snap _ _ end_ok Logic.eq_refl.
 rewrite /gate /ref /num T.value_mux !T.value_ref in W.
 cbn [E.type_of_fexpr] in W. unfold enabled in Enabled. rewrite Ty Enabled V in W.
 change (Store.acc 74969%num s=C.fit (Fuint 64) (zext 0 (RFJointBitsDUT.IF.normal_u (Store.acc 19145%num s)))) in W.
 by rewrite W zext0 (T.fit_at_width _ _ Len).
Qed.
End Run.
Print Assumptions tail.
End RFJointUpper.
