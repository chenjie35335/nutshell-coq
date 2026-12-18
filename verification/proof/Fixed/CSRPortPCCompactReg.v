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
From NutFixed Require Import CSRPortPCShortKind RFPortJointBits.
Module CSRPortPCCompactReg.
Import RFJointSignature ForwardNodes.ForwardNodes CSRPortPCShortKind.CSRPortPCShortKind.
Local Notation nodes:=CheckerSnapshot.CheckerSnapshot.nodes.
Definition pick (p:bool) (x y:VarOrder.T):=if p then x else y.
Definition port p:=pick p 56219%num 56241%num.
Definition formed (p:bool):=if p then JALR else JR.
Definition wire_id p:=pick p 73982%num 73978%num.
Definition gate_id p:=pick p 73980%num 73976%num.
Definition pos p:=pick p 73981%num 73977%num.
Definition valid p:=pick p 73979%num 73975%num.
Definition padded (bs:bits):=zext (32-size bs) bs.
Definition test_bits:=[::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true;true].
Definition value_bits (p:bool):=if p then [::false;true;false;false;false;false;false;false;false;false;false;false;true;false;false;true] else [::false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;true].
Lemma band f:check_node dictionary (node (wire_id f) (@Eprim_binop VarOrder.T Band (ref 19145%num) (lit test_bits))).
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma comp f:check_node dictionary (node (gate_id f) (@Eprim_binop VarOrder.T (Bcomp Beq) (lit (value_bits f)) (ref (wire_id f)))).
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma field f:check_node dictionary (node (pos f) (@Eprim_unop VarOrder.T (Uextr 11 7) (ref 19145%num))).
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma test f:check_node dictionary (node (valid f) (@Eprim_binop VarOrder.T (Bcomp Bneq) (ref (pos f)) (lit [::false]))).
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma both f:check_node dictionary (node (port f) (@Eprim_binop VarOrder.T Band (ref (gate_id f)) (ref (valid f)))).
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp dictionary.
Section Actual.
Context {choices phase states state te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem actual f word:
 ~~is_zero (Store.acc (port f) s) -> Store.acc 19145%num s=low 32 word ->
 matches (formed f) word /\ extract 11 7 word<>zeros 5.
Proof.
 move=> On Word.
 have Em:=nodes snap _ _ (find_member _ (band f)).
 have Ec:=nodes snap _ _ (find_member _ (comp f)).
 have Len:size (value_bits f)<=32 by destruct f;reflexivity.
 have [T V]:=band_literal_node _ _ _ _ _ _ _ _ _ _ (Logic.eq_refl true:size test_bits<=32) Logic.eq_refl (RFJointReadWord.typed snap) Em.
 have Size:size (Store.acc (wire_id f) s) = 32 by rewrite V fit_uint_low size_low.
 have Eq:=equal_literal_node _ _ _ _ _ _ _ _ _ _ Len Logic.eq_refl Size T Ec.
 rewrite V fit_uint_low Word in Eq.
 have [A [B _]]:=RFJointBits.raw snap (pos f) 19145%num 11 7 (field f).
 rewrite Word /extract (low_low _ (Logic.eq_refl true:12<=32)) in B.
 have [D W]:=node_legacy _ _ _ _ _ _ _ (nodes snap _ _ (find_member _ (test f))) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in W. cbn [L.type_of_fexpr ref lit] in W.
 have B0:Store.acc (pos f) s=extract 11 7 word:=B.
 rewrite A B0 in W.
 have E:TE.vtyp (valid f) te=Fuint 1:=D.
 have H:TE.vtyp (gate_id f) te=Fuint 1:=proj1 Ec.
 have [_ Out]:=node_legacy _ _ _ _ _ _ _ (nodes snap _ _ (find_member _ (both f))) Logic.eq_refl.
 rewrite value_binary !value_ref in Out. cbn [L.type_of_fexpr ref lit] in Out. rewrite H E in Out.
 rewrite Out Eq in On.
 pose a:=(padded (value_bits f)==low 32 (andB (low 32 word) (padded test_bits))).
 change (is_true (~~is_zero (C.fit (Fuint 1) (andB (zext 0 [::a]) (zext 0 (Store.acc (valid f) s)))))) in On.
 have Good:a /\ extract 11 7 word<>zeros 5.
 { rewrite !zext0 fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB in On.
   have Len1:=size_low 1 (Store.acc (valid f) s).
   case Truth:a in On |- *.
   - split;first reflexivity. move=> X. by rewrite W X in On.
   exfalso. move:On Len1. by case:(low 1 (Store.acc (valid f) s))=>[|[] [|x xs]]. }
 split;last exact (proj2 Good).
 have Z:=RFJointWBMatch.lift word (padded test_bits) (padded (value_bits f)) Logic.eq_refl (eqP (proj1 Good)).
 destruct f;exact Z.
Qed.
End Actual.
Print Assumptions actual.
End CSRPortPCCompactReg.
