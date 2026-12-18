From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortJoint RFPortPaired DUTAdd64Cone.
From NutFixed Require Import RFPortForwardOperands RFPortForwardHazard RFPortForwardIssue RFPortForwardLedger RFPortForwardSchedule RFPortCSRHistory.
From NutFixed Require Import RFPortJointReads RFPortForwardBank ForwardNodes.
From NutFixed Require Import RFPortJointOperands RFPortJointCycle RFPortDivUnsigned RFPortMulMore RFPortIntegerEffects.
From NutFixed Require Import RFPortShift RFPortCompare RFPortJointMultiply.
From NutFixed Require Import RFPortJointDynamic RFPortJointMixed RFPortJointWordReads RFPortJointRegister
 RFPortJointImmOwner RFPortALUWord RFPortJointRouted.
From NutFixed Require Import RFPortJointCompressed RFPortJointLiteral RFPortJointFormat RFPortJointCIKind RFPortJointCITags RFPortJointCIFlags RFPortJointCIBytes RFPortJointCIPorts RFPortJointCIRouting RFPortLink.
Module RFJointCIWitness.
Local Opaque lo_module_0_stmts.
Import RFJointCITags.
Inductive operation u : VarOrder.T -> nat -> RFJointRouted.origin -> RFJointFormat.code -> Prop :=
 | direct f a k : List.In f RFArithmetic.families -> RFALU.alu (RFArithmetic.op f) -> RFArithmetic.left f=RFJointRouted.sink a ->
   RFJointLiteral.selected u k (RFArithmetic.right f) -> operation u (RFArithmetic.out f) (RFALU.function (RFArithmetic.op f)) a k
 | via_alias f a k : List.In f RFArithmetic.families -> RFALU.alu (RFArithmetic.op f) -> RFArithmetic.left f=RFJointRouted.sink a ->
   RFArithmetic.right f=74839%num -> RFArithmetic.right_alias f=52564%num -> RFJointLiteral.selected u k 52564%num ->
   operation u (RFArithmetic.out f) (RFALU.function (RFArithmetic.op f)) a k
 | word k a fmt: RFALUWord.left k=RFJointRouted.sink a -> RFJointLiteral.selected u fmt (RFALUWord.right k) -> operation u (RFALUWord.output k) (RFALUWord.tag k) a fmt
 | shift k a: RFShift.left k=RFJointRouted.sink a -> RFShift.right k=52564%num -> RFJointLiteral.shift u ->
   operation u (RFShift.output k) (RFShift.tag k) a RFJointFormat.LI
 | cli: RFJointLiteral.selected u RFJointFormat.LI 52564%num -> operation u 56099%num 64 RFJointRouted.Zero RFJointFormat.LI.
Definition column n:=RFJointRouted.Compressed (nth
 (RFJointCompressed.Col 0%num 0%num 0%num (@Eref VarOrder.T 0%num) [::]) RFJointCompressed.columns n).
Lemma witness out u:List.In out RFJointCIKind.outputs ->
 RFJointCIFlags.granted (RFJointCIRouting.name out) u ->
 fu out=0 /\ exists a, operation u out (op out) a (RFJointCIBytes.form out) /\
 RFJointRouted.known a /\ RFJointRouted.number a u=to_nat (RFJointCIPorts.index out u).
Proof.
 unfold RFJointCIKind.outputs. move=> [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]] Lit;split;try reflexivity.
 - exists (column 0). split.
   + apply (word u RFALUWord.CADDIW (column 0) RFJointFormat.CI);try reflexivity;try exact Lit.
   + split;last reflexivity. by left.
 - exists (column 1). split.
   + apply (via_alias u (nth (RFArithmetic.Family RFArithmetic.MulHi 51691%num 51690%num 51692%num 51694%num 51693%num 30773%num 50550%num) RFArithmetic.families 7) (column 1) RFJointFormat.LI);try reflexivity;try exact Lit.
     do 7 right. by left.
   + split;last reflexivity. do 1 right. by left.
 - exists (column 3). split.
   + apply (shift u RFShift.CSRAI (column 3));try reflexivity;try exact Lit.
   + split;last reflexivity. do 3 right. by left.
 - exists (column 2). split.
   + apply (shift u RFShift.CSRLI (column 2));try reflexivity;try exact Lit.
   + split;last reflexivity. do 2 right. by left.
 - exists (column 0). split.
   + apply (shift u RFShift.CSLLI (column 0));try reflexivity;try exact Lit.
   + split;last reflexivity. by left.
 - exists RFJointRouted.Zero. split;first exact (cli u Lit). by split.
Qed.
Print Assumptions witness.
End RFJointCIWitness.
