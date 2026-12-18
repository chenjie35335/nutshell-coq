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

From NutFixed Require Import RFPortCSRFormat.
From NutFixed Require Import RFPortCSRImmediate.
From NutFixed Require Import RFPortJointWBShort RFPortJointWBWidth RFPortJointWBPins RFPortJointWBZero
 RFPortJointWBTable RFPortJointWBEvaluate RFPortJointKindInverse RFPortJointField CSRPortPriority.
Module RFJointDiscard.
Import CSRRead CSRPortPriority.CSRPortPriority.
Definition zero_field word :=
 extract 1 0 word=[::true;true] /\ extract 11 7 word=zeros 5.
Definition dtcare word :=
 extract 1 0 word<>[::true;true] /\
 exists query literal,size query=64 /\ literal=low 64 (andB word query) /\
 RFJointWBEvaluate.evaluate query literal RFJointWBTable.bottom RFJointWBTable.table=Some (from_nat 4 0).
Definition discarded word:=zero_field word \/ dtcare word.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary RFJointWBTable.table.
Theorem actual {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let s:=C.current_values st in
 discarded (Store.acc 83858%num s) -> RFJointWBPins.rd s=zeros 5.
Proof.
 move=> s [[Long Zero]|[Short [query [literal [Size [Hit Eval]]]]]].
 - have Full:Store.acc 85479%num s=[::false]:=RFJointWBWidth.normal_word snap true Long.
   by rewrite /RFJointWBPins.rd /enabled Full Zero.
 - have Compressed:enabled s 85479%num=true.
   { case H:(enabled s 85479%num);first reflexivity.
     exfalso. apply Short. exact (RFJointWBShort.compressed snap true H). }
   have Sel:=RFJointWBTable.selected snap _ _ _ Size Hit Eval.
   have Off:=RFJointWBZero.actual snap Sel.
   by rewrite /RFJointWBPins.rd Compressed Off.
Qed.
Print Assumptions actual.
End RFJointDiscard.
