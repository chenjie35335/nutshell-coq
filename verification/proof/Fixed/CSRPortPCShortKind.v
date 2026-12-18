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

From NutFixed Require Import RFPortJointWBEvaluate CSRPortDecoderTable.
From NutFixed Require Import RFPortJointWBPriority RFPortJointCompressedTable.
From NutFixed Require Import RFPortJointField.
Module CSRPortPCShortKind.
Import CheckerRows.CheckerRows CSRPortPriority.CSRPortPriority RFJointCompressedTable.
Inductive form:=BEQZ|BNEZ|J|JR|JALR.
Definition indirect f:=match f with JR|JALR=>true|_=>false end.
Definition selector f:=if indirect f then (zext 48 [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true;true]) else (zext 48 [::true;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true]).
Definition opcode f:=match f with
 |BEQZ=>(zext 48 [::true;false;false;false;false;false;false;false;false;false;false;false;false;false;true;true])|BNEZ=>(zext 48 [::true;false;false;false;false;false;false;false;false;false;false;false;false;true;true;true])|J=>(zext 48 [::true;false;false;false;false;false;false;false;false;false;false;false;false;true;false;true])|JR=>(zext 48 [::false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;true])|JALR=>(zext 48 [::false;true;false;false;false;false;false;false;false;false;false;false;true;false;false;true]) end.
Definition answer f:=from_nat 5 (match f with BEQZ|BNEZ=>9|J=>8|_=>16 end).
Definition matches f x:=opcode f=low 64 (andB x (selector f)).
Lemma lookup f:indirect f=false ->
 RFJointWBEvaluate.evaluate (selector f) (opcode f) bottom table=Some (answer f).
Proof. destruct f;intro H;try discriminate H;vm_compute;reflexivity. Qed.
Lemma offset f:indirect f=true ->
 RFJointWBPriority.evaluate (selector f) 11 7 (zeros 5) (opcode f) bottom table=Some (answer f).
Proof. destruct f;intro H;try discriminate H;vm_compute;reflexivity. Qed.
Lemma length f x:matches f x ->extract 1 0 x=[::~~indirect f;indirect f].
Proof.
 move=> H.
 have Low:extract 1 0 (selector f)=ones 2 by destruct f;reflexivity.
 have Q:=DecoderMaskExtract.fitted_masked_match_field 1 0 64 x (selector f) (opcode f) Logic.eq_refl Low H.
 by rewrite Q;destruct f.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp table bottom positions.
Theorem actual {choices phase states state te} (snap:S.snapshot choices phase states state te) f:
 let s:=C.current_values state in
 matches f (Store.acc 83858%num s) ->
 (indirect f=true ->extract 11 7 (Store.acc 83858%num s)<>zeros 5) ->
 Store.acc 85546%num s=answer f.
Proof.
 move=> s Pattern Valid. have Size:size (selector f)=64 by destruct f;reflexivity.
 case Ind:(indirect f);last exact (selected snap _ _ _ Size Pattern (lookup _ Ind)).
 rewrite -output.
 refine (RFJointWBPriority.priority (selector f) 11 7 (zeros 5) Size choices phase s te 83858%num bottom
    (wire snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.wires true)) Logic.eq_refl (Valid Ind)
    table _ _ _ Pattern (offset _ Ind)).
 move=> d e M. exact (S.nodes snap _ _ (member _ M)).
Qed.
Print Assumptions actual.
End CSRPortPCShortKind.
