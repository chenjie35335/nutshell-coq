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
From NutFixed Require Import RFPortJointSignature RFPortJointSignatureOne RFPortJointWBNonzero
 RFPortJointTicket RFPortJointDestination RFPortJointDestinationISA CheckerSnapshot.
From NutFixed Require Import RFPortJointWBCatalog RFPortJointWBKind RFPortJointWBSkip RFPortJointWBResult
 RFPortJointSignatureMask RFPortJointWBEncoding RFPortJointWBEnable RFPortJointWBTarget RFPortJointWBPins
 CSRPortDecoderFault.
Module RFJointWBChoice.
Import RFJointTicket RFJointSignatureOne RFJointSignature.
Definition free x :=
 (Store.acc 8367%num x=from_nat 3 1 -> is_zero (Store.acc 76496%num x)=true /\
   is_zero (Store.acc 76024%num x)=true /\ is_zero (Store.acc 76021%num x)=true) /\
 (Store.acc 8367%num x=from_nat 3 3 -> is_zero (Store.acc 76485%num x)=true).
Lemma permitted x:free x -> RFJointWBEnable.allowed x=true.
Proof.
 move=> [Mem Sys]. unfold RFJointWBEnable.allowed, RFJointWBEnable.qualifies.
 case A:(Store.acc 8367%num x==from_nat 3 1);case B:(Store.acc 8367%num x==from_nat 3 3).
 - by rewrite (eqP A) in B.
 - have [X [Y Z]]:=Mem (eqP A). rewrite X Y Z.
   by case:(~~ is_zero _ && is_zero _).
 - rewrite (Sys (eqP B)). by case:(~~ is_zero _ && is_zero _).
 - by case:(~~ is_zero _ && is_zero _).
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes columns.
Theorem enabled {choices phase states st te} (snap:S.snapshot choices phase states st te)
 {other ph prev pk ty} (packet:S.snapshot other ph prev pk ty) x:
 let s:=C.current_values st in let p:=C.current_values pk in
 rd s (RFJointDestinationISA.format s)<>0 ->
 Store.acc 19145%num s=low 32 (Store.acc 83858%num p) ->
 free x -> CSRPortDecoderFault.CSRPortDecoderFault.clear true p ->
 RFJointWBTarget.commit x p=true /\ RFJointWBEncoding.decoded (RFJointDestinationISA.format s) p.
Proof.
 move=> s p NZ Eq Free Ok. split;last exact (RFJointWBCatalog.decoded snap packet NZ Eq).
 have [Nonzero _]:=RFJointWBResult.required snap NZ.
 unfold RFJointDestinationISA.format,writer in NZ.
 case E:(List.find (RFJointDestination.active s) writes)=>[r|] in NZ;last by exfalso;apply NZ.
 have [R Hit]:=@List.find_some _ _ _ _ E.
 have [k [K [Id G]]]:=RFJointSignatureOne.cause r R Hit.
 have Pat:=RFJointSignatureMask.from_gate snap k K G.
 have Ex:=RFJointWBSkip.skip snap _ G.
 rewrite Eq in Pat Ex Nonzero.
 have Away: extract (RFJointWBKind.hi (gate k)) (RFJointWBKind.lo (gate k))
   (low 32 (Store.acc 83858%num p))<>RFJointWBKind.bad (gate k).
 { rewrite /RFJointWBKind.hi /RFJointWBKind.lo /RFJointWBKind.bad.
   case:(RFJointWBKind.large _);last exact Ex.
   by rewrite -(@low_as_extract 32 _ Logic.eq_refl) (low_low _ (leqnn 32)). }
 have Pulse:=RFJointWBKind.intent packet _ K Pat Away Ok.
 by rewrite /RFJointWBTarget.commit /RFJointWBPins.writes Pulse (permitted _ Free).
Qed.
Print Assumptions enabled.
End RFJointWBChoice.
