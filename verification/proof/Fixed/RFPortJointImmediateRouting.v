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
From NutFixed Require Import RFPortJointRegisterKind RFPortJointRegisterBytes RFPortJointRegisterPorts.
From NutFixed Require Import RFPortJointImmediateTags RFPortJointImmediateDecode RFPortJointImmPacket RFPortJointImmFlag RFPortJointImmValue RFPortJointRS1Mux RFPortJointLoadSrc RFPortJointWBSource CSRPortDecoderPaths CSRPortOpcode CSRPortQueueRead CSRPortQueuePush.
From NutFixed Require Import RFPortForwardDecode.
Module RFJointImmediateRouting.
Lemma from_kind {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let s:=C.current_values st in
 Store.acc 85433%num s=from_nat 4 4 -> extract 1 0 (Store.acc 83858%num s)=[::true;true] ->
 C.fit (Fuint 1) (Store.acc 3349%num s)=[::false] /\
 C.fit (Fuint 5) (Store.acc 3345%num s)=extract 19 15 (low 32 (Store.acc 83858%num s)).
Proof.
 move=> s Tag Pair.
 have [K I]:=RFForwardDecode.packet snap true Tag Pair.
 change (Store.acc 3349%num s=[::false]) in K.
 change (Store.acc 3345%num s=extract 19 15 (Store.acc 83858%num s)) in I.
 rewrite K I. split;first reflexivity. exact (RFJointLoadSrc.trim _).
Qed.
Import CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Import RFJointTicket RFJointSignatureOne RFJointSignature.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes columns.
Theorem actual {choices phase states st te} (snap:S.snapshot choices phase states st te)
 {other ph prev pk ty} (packet:S.snapshot other ph prev pk ty) r:
 let s:=C.current_values st in let p:=C.current_values pk in
 is_zero (Store.acc 11610%num s)=false ->
 rd s (RFJointDestinationISA.format s)<>0 ->
 writer s=Some r -> row_data r \in RFJointImmediateTags.outputs ->
 Store.acc 19145%num s=low 32 (Store.acc 83858%num p) ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear true p ->
 C.fit (Fuint 1) (Store.acc 3349%num p)=[::false] /\
 C.fit (Fuint 5) (Store.acc 3345%num p)=Store.acc 26367%num s /\
 decoded SrcKind true p=[::true] /\ decoded RfSrc true p=zeros 5 /\
 decoded Immediate true p=Store.acc 52564%num s /\
 decoded FunctionalUnit true p=from_nat 3 0 /\
 decoded Op true p=from_nat 7 (RFJointImmediateTags.op (row_data r)).
Proof.
 move=> s p Live NZ E Row Eq Ok.
 have [Nonzero _]:=RFJointWBResult.required snap NZ.
 unfold writer in E.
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
 rewrite Id in Row.
 have [Kind [Pair Controls]]:=RFJointImmediateDecode.shaped packet k K Row Pat Away Ok.
 have T:=N.all_list_member _ _ _ _ RFJointImmediateTags.table K.
 rewrite /RFJointImmediateTags.properties Row in T.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[_ /andP[_ /andP[/eqP P /eqP Sign]]]]]]]:=T.
 have Left:=RFJointRS1Mux.register snap k Live K G.
 rewrite P in Left. change (Store.acc 26367%num s=extract 19 15 (Store.acc 19145%num s)) in Left.
 have [L I]:=from_kind packet Kind Pair.
 have [J [Z M]]:=RFJointImmPacket.packet packet true Kind Pair.
 have Imm:=RFJointImmValue.actual snap (RFJointImmFlag.active snap k K G Live Sign).
 rewrite Left Eq Id. split;first exact L. split;first exact I.
 split;first exact J. split;first exact Z. split;last exact Controls.
 rewrite Imm Eq M (CSRPortDecoderPaths.CSRPortDecoderPaths.word_value packet true).
 change (RFJointImmValue.immediate (CSRPortThreeView.CSRPortThreeView.payload (C.fit (Fuint 64) (Store.acc 83858%num p))) =
   RFJointImmValue.immediate (low 32 (Store.acc 83858%num p))).
 by rewrite RFJointWBSource.shrink.
Qed.
Print Assumptions actual.
End RFJointImmediateRouting.
