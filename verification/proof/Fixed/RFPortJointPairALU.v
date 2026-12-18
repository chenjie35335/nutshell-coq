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
From NutFixed Require Import RFPortJointRegister RFPortJointRouted RFPortJointWide RFPortALUWord RFPortJointPairTags RFPortJointPairKind RFPortJointPairPrime RFPortJointCompressed RFPortJointWordReads.
Module RFJointPairALU.
Import RFJointPairTags.
Definition column n:=RFJointWide.Regular (RFJointRouted.Compressed (nth
 (RFJointCompressed.Col 0%num 0%num 0%num (@Eref VarOrder.T 0%num) [::]) RFJointCompressed.columns n)).
Definition word n:=RFJointWide.WordColumn (nth
 (RFJointWordReads.Col 0%num 0%num 0%num (@Eref VarOrder.T 0%num) [::]) RFJointWordReads.columns n).
Definition matching a out r:=forall u w x older,
 RFJointOperands.access (to_nat (Store.acc (RFJointPairPrime.chosen r out) u)) r w [::] x older ->
 RFJointWide.issue a r u w [::] x older.
Lemma witness out:List.In out RFJointPairKind.outputs ->
 fu out=0 /\ exists a b, RFJointWide.operation out (op out) a b /\
 matching a out false /\ matching b out true.
Proof.
 unfold RFJointPairKind.outputs. move=> [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];split;try reflexivity.
 - exists (word 1),(word 3). split.
   + exact (RFJointWide.word RFALUWord.CSUBW (word 1) (word 3) Logic.eq_refl Logic.eq_refl).
   + split.
     * move=> u w x older Bus. split;last exact Bus. do 1 right. by left.
     * move=> u w x older Bus. split;last exact Bus. do 3 right. by left.
 - exists (word 0),(word 2). split.
   + exact (RFJointWide.word RFALUWord.CADDW (word 0) (word 2) Logic.eq_refl Logic.eq_refl).
   + split.
     * move=> u w x older Bus. split;last exact Bus. by left.
     * move=> u w x older Bus. split;last exact Bus. do 2 right. by left.
 - exists (column 4),(column 5). split.
   + apply (RFJointWide.alu (nth (RFArithmetic.Family RFArithmetic.MulHi 51691%num 51690%num 51692%num 51694%num 51693%num 30773%num 50550%num) RFArithmetic.families 2));try reflexivity.
     do 2 right. by left.
   + split.
     * move=> u w x older Bus. split;last exact Bus. do 4 right. by left.
     * move=> u w x older Bus. split;last exact Bus. do 5 right. by left.
 - exists (column 6),(column 7). split.
   + apply (RFJointWide.alu (nth (RFArithmetic.Family RFArithmetic.MulHi 51691%num 51690%num 51692%num 51694%num 51693%num 30773%num 50550%num) RFArithmetic.families 3));try reflexivity.
     do 3 right. by left.
   + split.
     * move=> u w x older Bus. split;last exact Bus. do 6 right. by left.
     * move=> u w x older Bus. split;last exact Bus. do 7 right. by left.
 - exists (column 8),(column 9). split.
   + apply (RFJointWide.alu (nth (RFArithmetic.Family RFArithmetic.MulHi 51691%num 51690%num 51692%num 51694%num 51693%num 30773%num 50550%num) RFArithmetic.families 4));try reflexivity.
     do 4 right. by left.
   + split.
     * move=> u w x older Bus. split;last exact Bus. do 8 right. by left.
     * move=> u w x older Bus. split;last exact Bus. do 9 right. by left.
 - exists (column 10),(column 11). split.
   + apply (RFJointWide.alu (nth (RFArithmetic.Family RFArithmetic.MulHi 51691%num 51690%num 51692%num 51694%num 51693%num 30773%num 50550%num) RFArithmetic.families 5));try reflexivity.
     do 5 right. by left.
   + split.
     * move=> u w x older Bus. split;last exact Bus. do 10 right. by left.
     * move=> u w x older Bus. split;last exact Bus. do 11 right. by left.
Qed.
Theorem accepts e u w x older out :
 List.In out RFJointPairKind.outputs -> selected e u=Some out -> wrote (index e) w=true ->
 RFCommit.owner (x::older)=Some x ->
 Store.acc 8279%num w=from_nat 3 (fu out) ->
 Store.acc 76115%num x=from_nat 7 (op out) ->
 (forall r,RFJointOperands.access (to_nat (Store.acc (RFJointPairPrime.chosen r out) u)) r w [::] x older) ->
 RFJointWide.accepts e u w (x::older).
Proof.
 move=> K Sel Hit Own Unit Tag Pair.
 have [U [a [b [Op [L D]]]]]:=witness _ K.
 rewrite U in Unit.
 exact (RFJointWide.commit _ _ _ _ _ _ x [::] older a b Op Sel Hit Logic.eq_refl Own Unit Tag
   (L _ _ _ _ (Pair false)) (D _ _ _ _ (Pair true))).
Qed.
Print Assumptions accepts.
End RFJointPairALU.
