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
From NutFixed Require Import CSRPortPCPattern CSRPortPCFullKind CSRPortPCShortKind CSRPortPCSmallFormat
 CSRPortPCBitsControl CSRPortPCCompactBits CSRPortPCCompactPath CSRPortDecoderFault.
Module CSRPortPCPatternKind.
Import CSRRead CSRPortPCPattern.CSRPortPCPattern.
Definition compressed f:=match f with BEQZ|BNEZ|CJ=>true|_=>false end.
Definition branch f:=match f with CJ|JAL=>false|_=>true end.
Definition form f:=match f with
 |BEQ=>CSRPortPCFullKind.CSRPortPCFullKind.EQ
 |BNE=>CSRPortPCFullKind.CSRPortPCFullKind.NE
 |BLT=>CSRPortPCFullKind.CSRPortPCFullKind.LT
 |BGE=>CSRPortPCFullKind.CSRPortPCFullKind.GE
 |BLTU=>CSRPortPCFullKind.CSRPortPCFullKind.LTU
 |BGEU=>CSRPortPCFullKind.CSRPortPCFullKind.GEU
 |JAL=>CSRPortPCFullKind.CSRPortPCFullKind.JAL
 |_=>CSRPortPCFullKind.CSRPortPCFullKind.JAL
 end.
Definition tiny f:=match f with
 |BEQZ=>CSRPortPCShortKind.CSRPortPCShortKind.BEQZ
 |BNEZ=>CSRPortPCShortKind.CSRPortPCShortKind.BNEZ
 |_=>CSRPortPCShortKind.CSRPortPCShortKind.J end.
(* The existing CompactBits tag names are positional. Map through actual payload identifiers. *)
Definition tag f:=match f with
 |BEQZ=>CSRPortPCCompactBits.CSRPortPCCompactBits.BNEZ
 |BNEZ=>CSRPortPCCompactBits.CSRPortPCCompactBits.BEQZ
 |_=>CSRPortPCCompactBits.CSRPortPCCompactBits.JAL end.
Lemma standard f: compressed f=false ->
 CSRPortPCBitsControl.CSRPortPCBitsControl.eligible (slot f) /\
 CSRPortPCBitsControl.CSRPortPCBitsControl.branch (slot f)=branch f.
Proof. destruct f;intro H;try discriminate H;split;reflexivity. Qed.
Lemma compact f:compressed f=true ->
 CSRPortPCCompactBits.CSRPortPCCompactBits.node (tag f)=slot f /\
 CSRPortPCCompactBits.CSRPortPCCompactBits.branch (tag f)=branch f.
Proof. destruct f;intro H;try discriminate H;split;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Theorem actual {choices phase states state te} (snap:S.snapshot choices phase states state te) f:
 let s:=C.current_values state in
 CSRPortDecoderFault.CSRPortDecoderFault.clear true s ->
 matches f (Store.acc 83858%num s) ->
 Store.acc 85433%num s=from_nat 4 (if branch f then 1 else 7) /\
 extract 1 0 (Store.acc 83858%num s)=[::true;~~compressed f] /\
 (compressed f=true ->Store.acc 85546%num s=CSRPortPCCompactPath.CSRPortPCCompactPath.value (branch f)).
Proof.
 move=> s Clean Pattern.
 case Short:(compressed f).
 - have Code:CSRPortPCShortKind.CSRPortPCShortKind.matches (tiny f) (Store.acc 83858%num s).
   { destruct f;try discriminate Short;exact Pattern. }
   have OK:CSRPortPCShortKind.CSRPortPCShortKind.indirect (tiny f)=true ->
     extract 11 7 (Store.acc 83858%num s)<>zeros 5 by destruct f;discriminate.
   have K:=CSRPortPCSmallFormat.CSRPortPCSmallFormat.actual snap _ Clean Code OK.
   have B:=CSRPortPCShortKind.CSRPortPCShortKind.length _ _ Code.
   have I:=CSRPortPCShortKind.CSRPortPCShortKind.actual snap _ Code OK.
   destruct f;try discriminate Short;exact (conj K (conj B (fun _=>I))).
 have Code:CSRPortPCFullKind.CSRPortPCFullKind.matches (form f) (Store.acc 83858%num s).
 { destruct f;try discriminate Short;exact Pattern. }
 have K:=CSRPortPCFullKind.CSRPortPCFullKind.actual snap _ Clean Code.
 have B:=CSRPortPCFullKind.CSRPortPCFullKind.length _ _ Code.
 split;first (destruct f;try discriminate Short;exact K).
 split;first exact B. discriminate.
Qed.
Print Assumptions actual.
End CSRPortPCPatternKind.
