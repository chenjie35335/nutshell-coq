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
Module CSRPortPCPattern.
Import RFJointSignature ForwardNodes.ForwardNodes.
Local Notation nodes:=CheckerSnapshot.CheckerSnapshot.nodes.
Inductive op:=BEQ|BNE|BLT|BGE|BLTU|BGEU|JAL|BEQZ|BNEZ|CJ.
Definition gate_id (i:op):VarOrder.T:=match i with
 |BEQ=>65014%num
 |BNE=>64988%num
 |BLT=>64962%num
 |BGE=>64936%num
 |BLTU=>64910%num
 |BGEU=>64884%num
 |JAL=>65191%num
 |BEQZ=>56163%num
 |BNEZ=>56106%num
 |CJ=>56275%num
 end.
Definition slot (i:op):VarOrder.T:=match i with
 |BEQ=>74964%num
 |BNE=>74962%num
 |BLT=>74960%num
 |BGE=>74958%num
 |BLTU=>74956%num
 |BGEU=>74954%num
 |JAL=>74968%num
 |BEQZ=>74886%num
 |BNEZ=>74884%num
 |CJ=>74890%num
 end.
Definition wire_id (i:op):VarOrder.T:=match i with
 |BEQ=>75126%num
 |BNE=>75127%num
 |BLT=>75128%num
 |BGE=>75129%num
 |BLTU=>75130%num
 |BGEU=>75131%num
 |JAL=>75112%num
 |BEQZ=>75713%num
 |BNEZ=>75714%num
 |CJ=>75315%num
 end.
Definition value_bits (i:op):bits:=match i with
 |BEQ=>[::true;true;false;false;false;true;true]
 |BNE=>[::true;true;false;false;false;true;true;false;false;false;false;false;true]
 |BLT=>[::true;true;false;false;false;true;true;false;false;false;false;false;false;false;true]
 |BGE=>[::true;true;false;false;false;true;true;false;false;false;false;false;true;false;true]
 |BLTU=>[::true;true;false;false;false;true;true;false;false;false;false;false;false;true;true]
 |BGEU=>[::true;true;false;false;false;true;true;false;false;false;false;false;true;true;true]
 |JAL=>[::true;true;true;true;false;true;true]
 |BEQZ=>[::true;false;false;false;false;false;false;false;false;false;false;false;false;false;true;true]
 |BNEZ=>[::true;false;false;false;false;false;false;false;false;false;false;false;false;true;true;true]
 |CJ=>[::true;false;false;false;false;false;false;false;false;false;false;false;false;true;false;true]
 end.
Definition test_bits (i:op):bits:=match i with
 |BEQ=>[::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true]
 |BNE=>[::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true]
 |BLT=>[::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true]
 |BGE=>[::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true]
 |BLTU=>[::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true]
 |BGEU=>[::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true]
 |JAL=>[::true;true;true;true;true;true;true]
 |BEQZ=>[::true;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true]
 |BNEZ=>[::true;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true]
 |CJ=>[::true;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true]
 end.
Definition padded (bs:bits):=zext (32-size bs) bs.
Definition matches f word:=zext 32 (padded (value_bits f))=low 64 (andB word (zext 32 (padded (test_bits f)))).
Lemma band f:check_node dictionary (node (wire_id f) (@Eprim_binop VarOrder.T Band (ref 19145%num) (lit (test_bits f)))).
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma comp f:check_node dictionary (node (gate_id f) (@Eprim_binop VarOrder.T (Bcomp Beq) (lit (value_bits f)) (ref (wire_id f)))).
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp dictionary.
Section Actual.
Context {choices phase states state te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma compare f: Store.acc (gate_id f) s=[::padded (value_bits f)==low 32 (andB (Store.acc 19145%num s) (padded (test_bits f)))].
Proof.
 have Em:=nodes snap _ _ (find_member _ (band f)).
 have Ec:=nodes snap _ _ (find_member _ (comp f)).
 have M:size (test_bits f)<=32 by destruct f;reflexivity.
 have L:size (value_bits f)<=32 by destruct f;reflexivity.
 have [T V]:=band_literal_node _ _ _ _ _ _ _ _ _ _ M Logic.eq_refl (RFJointReadWord.typed snap) Em.
 have Size:size (Store.acc (wire_id f) s) = 32 by rewrite V fit_uint_low size_low.
 have Eq:=equal_literal_node _ _ _ _ _ _ _ _ _ _ L Logic.eq_refl Size T Ec.
 by rewrite Eq V fit_uint_low.
Qed.
Theorem lift f word: ~~ is_zero (Store.acc (gate_id f) s) -> Store.acc 19145%num s=low 32 word ->
 matches f word.
Proof.
 rewrite (compare f). move=> On Word. rewrite Word in On.
 apply RFJointWBMatch.lift; first by destruct f;reflexivity.
 apply/eqP. case X:(padded (value_bits f)==low 32 (andB (low 32 word) (padded (test_bits f)))) in On |- *;[reflexivity|discriminate On].
Qed.
End Actual.
Print Assumptions lift.
End CSRPortPCPattern.
