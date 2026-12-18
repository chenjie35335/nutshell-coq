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
From NutFixed Require Import RFPortJointImmRoutes RFPortJointFormatRef.
From NutFixed Require Import CSRPortPCPattern.
Module CSRPortPCPatternGate.
Import CSRRead RFJointImmediate RFJointFormatRef CSRPortPCPattern.CSRPortPCPattern.
Definition checks f:=all (fun a => (payload a==slot f) ==> (test a==gate_id f)) wide.
Lemma bound f:checks f.
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma not_last f:74969%num<>slot f.
Proof. destruct f;discriminate. Qed.
Lemma active s f xs:
 all (fun a => (payload a==slot f) ==> (test a==gate_id f)) xs ->
 selected s xs=Some (64,slot f) ->enabled s (gate_id f)=true.
Proof.
 elim:xs=> [|a tail IH]; first by [].
 move=> /andP [Head Rest]. cbn [selected].
 case E:(enabled s (test a));last exact (IH Rest).
 move=> [W Same]. have Eq:=eqP (implyP Head (introT eqP Same)). by rewrite -Eq.
Qed.
Theorem mask {choices phase states state te} (snap:S.snapshot choices phase states state te) f word:
 let s:=C.current_values state in arm_at s 64 (slot f) ->Store.acc 19145%num s=low 32 word ->
 matches f word.
Proof.
 move=> s [_ H] Word. apply (lift snap f word);last exact Word.
 change (enabled s (gate_id f)=true). apply (active _ _ _ (bound f)).
 unfold source in H. case E:(selected s wide) in H |- *;first by rewrite H.
 exfalso. apply (not_last f). exact (f_equal snd H).
Qed.
Print Assumptions mask.
End CSRPortPCPatternGate.
