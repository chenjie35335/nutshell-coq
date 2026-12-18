From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import EventPortVector EventPortReferenceVector CSRPortData.
From NutProof Require Import DecoderMaskSemantics.
From NutFixed Require Import CSRPortDecode CSRPortTrapLogic ActualEdgeSnapshot EventPortSources TLBExecution.
From NutFixed Require Import CSRPortTrapPulse RFPortJointWBChoice RFPortJointWBEnable
 RFPortJointHazardFault.
From NutFixed Require Import RFPortJointWBResolution CSRPortIdleWiring.
From NutFixed Require Import RFPortJointFaultProjection.
Module RFJointFaultBlock.

Import CSRPortIdleWiring.CSRPortIdleWiring.
Import CSRPortTrapPulse.CSRPortTrapPulse.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 EventPortVector.EventPortVector EventPortReferenceVector.EventPortReferenceVector
 DecoderMaskSemantics.DecoderMaskSemantics CSRPortData.CSRPortData.
Import CSRPortDecode.CSRPortDecode CSRPortTrapLogic.CSRPortTrapLogic.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition memory u:= active u 72336%num || active u 70675%num ||
 active u 70649%num || active u 70629%num.
Definition blocks u x:=
 ((Store.acc 8367%num x==from_nat 3 1) && memory u) ||
 ((Store.acc 8367%num x==from_nat 3 3) && active u 19315%num).
Definition consistent x u :=
 RFJointFaultProjection.fired x 80463%num=active u 70649%num /\
 RFJointFaultProjection.fired x 80462%num=active u 70629%num /\
 RFJointFaultProjection.fired x 4302%num=active u 72336%num /\
 RFJointFaultProjection.fired x 4300%num=active u 70675%num.
Section Run.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation x:=(C.current_values st).
Lemma projected u:
 consistent x u ->
 (~~is_zero (Store.acc 76496%num x) || ~~is_zero (Store.acc 76024%num x) ||
 ~~is_zero (Store.acc 76021%num x))=memory u.
Proof.
 move=> [LD [ST [LP SP]]].
 rewrite (RFJointFaultProjection.signals snap).
 by rewrite /memory -LP -SP -LD -ST.
Qed.
Lemma dropped u past:
 consistent x u ->
 Store.acc 75994%num x=[::true] ->
 Store.acc 8367%num x=from_nat 3 1 ->
 memory u=true ->
 RFJointWBResolution.dropped x past.
Proof.
 move=> Flags EX Unit Mem.
 have V:active x 75994%num=true by rewrite /active EX.
 have Flush: ~~ is_zero (Store.acc 8409%num x) && is_zero (Store.acc 8351%num x)=true.
 { rewrite (n75994 snap) (n75993 snap) (n76497 snap) /active negbK in V. exact V. }
 have Failure:=projected u Flags. rewrite Mem in Failure.
 left. rewrite /RFJointWBResolution.silent /RFJointWBEnable.allowed /RFJointWBEnable.qualifies Flush Unit.
 move:Failure. by case:(is_zero (Store.acc 76496%num x));case:(is_zero (Store.acc 76024%num x));case:(is_zero (Store.acc 76021%num x));rewrite ?orbT.
Qed.
Lemma allowed u:
 consistent x u ->
 active u 19315%num=true ->
 blocks u x=false -> RFJointWBChoice.free x.
Proof.
 move=> Flags Trap No. unfold blocks in No. rewrite Trap andbT in No.
 split.
 - move=> Unit. rewrite Unit eqxx andTb in No.
   have Mem:memory u=false by move:No;case:(memory u).
   have F:=projected u Flags. rewrite Mem in F.
   move:F. by case:(is_zero (Store.acc 76496%num x));case:(is_zero (Store.acc 76024%num x));case:(is_zero (Store.acc 76021%num x));auto.
 - move=> Unit. by rewrite Unit eqxx orbT in No.
Qed.
End Run.
Print Assumptions dropped.
Print Assumptions allowed.
End RFJointFaultBlock.
