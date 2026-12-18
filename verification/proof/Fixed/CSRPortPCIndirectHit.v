From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import RFPortLoadReference.
From NutProof Require DecoderMaskProjection.
From NutFixed Require Import RFPortJointSignature RFPortJointSignatureTypes RFPortJointReadWord.
From NutFixed Require Import RFPortJointWBMatch ForwardNodes.
Module CSRPortPCIndirectHit.
Import RFJointSignature ForwardNodes.ForwardNodes.
Local Notation nodes:=CheckerSnapshot.CheckerSnapshot.nodes.
Definition wire_id:=75613%num.
Definition gate_id:=65038%num.
Definition value_bits:=[::true;true;true;false;false;true;true].
Definition test_bits:=[::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true].
Definition padded (bs:bits):=zext (32-size bs) bs.
Definition matches word:=zext 32 (padded (value_bits))=low 64 (andB word (zext 32 (padded (test_bits)))).
Lemma band:check_node dictionary (node (wire_id) (@Eprim_binop VarOrder.T Band (ref 19145%num) (lit (test_bits)))).
Proof. vm_compute;reflexivity. Qed.
Lemma comp:check_node dictionary (node (gate_id) (@Eprim_binop VarOrder.T (Bcomp Beq) (lit (value_bits)) (ref (wire_id)))).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp dictionary.
Section Actual.
Context {choices phase states state te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma compare: Store.acc (gate_id) s=[::padded (value_bits)==low 32 (andB (Store.acc 19145%num s) (padded (test_bits)))].
Proof.
 have Em:=nodes snap _ _ (find_member _ band).
 have Ec:=nodes snap _ _ (find_member _ comp).
 have M:size (test_bits)<=32 by reflexivity.
 have L:size (value_bits)<=32 by reflexivity.
 have [T V]:=band_literal_node _ _ _ _ _ _ _ _ _ _ M Logic.eq_refl (RFJointReadWord.typed snap) Em.
 have Size:size (Store.acc (wire_id) s) = 32 by rewrite V fit_uint_low size_low.
 have Eq:=equal_literal_node _ _ _ _ _ _ _ _ _ _ L Logic.eq_refl Size T Ec.
 by rewrite Eq V fit_uint_low.
Qed.
Theorem lift word: ~~ is_zero (Store.acc (gate_id) s) -> Store.acc 19145%num s=low 32 word ->
 matches word.
Proof.
 rewrite (compare). move=> On Word. rewrite Word in On.
 apply RFJointWBMatch.lift; first by reflexivity.
 apply/eqP. case X:(padded (value_bits)==low 32 (andB (low 32 word) (padded (test_bits)))) in On |- *;[reflexivity|discriminate On].
Qed.
End Actual.
Print Assumptions lift.
End CSRPortPCIndirectHit.
