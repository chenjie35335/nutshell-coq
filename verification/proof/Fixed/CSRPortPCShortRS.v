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
From NutFixed Require Import RFPortJointWBPriority RFPortJointCompressedRFTable.
From NutFixed Require Import RFPortJointField.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import RFPortJointCompressedRFBus CSRPortPCShortKind RFPortJointCIRoute RFPortJointCompressedRFArms RFPortJointCompressedRFSelector.
Module CSRPortPCShortRS.
Import CheckerRows.CheckerRows CSRPortPriority.CSRPortPriority RFJointCompressedRFTable CSRPortPCShortKind.CSRPortPCShortKind.
Lemma result f:indirect f=true ->
 RFJointWBPriority.evaluate (selector f) 11 7 (zeros 5) (opcode f) bottom table=Some (from_nat 4 4).
Proof. destruct f;intro H;try discriminate H;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp table bottom positions.
Theorem actual {choices phase states state te} (snap:S.snapshot choices phase states state te) f:
 let s:=C.current_values state in
 matches f (Store.acc 83858%num s) ->
 indirect f=true ->extract 11 7 (Store.acc 83858%num s)<>zeros 5 ->
 Store.acc 85433%num s=from_nat 4 4 ->
 Store.acc 3349%num s=[::false] /\
 Store.acc 3345%num s=extract 11 7 (Store.acc 83858%num s).
Proof.
 move=> s Pattern Ind NZ Tag.
 have Size:size (selector f)=64 by destruct f;reflexivity.
 have Base:Store.acc 85831%num s=from_nat 4 4.
 { rewrite -output.
   refine (RFJointWBPriority.priority (selector f) 11 7 (zeros 5) Size choices phase s te 83858%num bottom
    (wire snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.wires true)) Logic.eq_refl NZ
    table _ _ _ Pattern (result _ Ind)).
   move=> d e M. exact (S.nodes snap _ _ (member _ M)). }
 have One:=RFJointCompressedRFArms.actual snap 4 (or_intror (or_introl Logic.eq_refl)) Base.
 have B:=CSRPortPCShortKind.CSRPortPCShortKind.length f _ Pattern.
 rewrite Ind in B.
 have [K I]:=RFJointCIRoute.packet snap true false Tag B.
 split;first exact K.
 change (Store.acc 3345%num s=C.fit (Fuint 5) (Store.acc 85737%num s)) in I.
 rewrite I One. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite /RFJointCompressedRFArms.payload /RFJointCompressedRFBus.result /RFJointCompressedRFArms.full size_extract.
Qed.
Print Assumptions actual.
End CSRPortPCShortRS.
