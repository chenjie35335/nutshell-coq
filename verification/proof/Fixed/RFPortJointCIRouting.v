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
From NutFixed Require Import RFPortJointCIKind RFPortJointCIBytes RFPortJointCIPorts RFPortJointCIFlags RFPortJointCISelectors.
From NutFixed Require Import RFPortJointPacket RFPortJointFormat RFPortJointWBSource CSRPortQueuePush CSRPortQueueRead CSRPortDecoderPaths.
Module RFJointCIRouting.
Import RFJointTicket RFJointSignatureOne RFJointSignature.
Definition name (out:VarOrder.T):=if out==52557%num then RFJointCIFlags.AddW else if out==55059%num then RFJointCIFlags.AndI
 else if out==55211%num then RFJointCIFlags.SraI else if out==55366%num then RFJointCIFlags.SrlI
 else if out==55517%num then RFJointCIFlags.SllI else RFJointCIFlags.LoadI.
Definition mapped k:=(sink k \in RFJointCIKind.outputs) ==> (gate k==RFJointCIFlags.flag (name (sink k))).
Lemma coverage:all mapped columns.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes columns.
Theorem actual {choices phase states st te} (snap:S.snapshot choices phase states st te)
 {other ph prev pk ty} (packet:S.snapshot other ph prev pk ty) r:
 let s:=C.current_values st in let p:=C.current_values pk in
 is_zero (Store.acc 11610%num s)=false ->
 rd s (RFJointDestinationISA.format s)<>0 ->
 writer s=Some r -> row_data r \in RFJointCIKind.outputs ->
 Store.acc 19145%num s=low 32 (Store.acc 83858%num p) ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear true p ->
 C.fit (Fuint 1) (Store.acc 3349%num p)=[::false] /\
 C.fit (Fuint 5) (Store.acc 3345%num p)=RFJointCIPorts.index (row_data r) s /\
 C.fit (Fuint 1) (Store.acc 3348%num p)=[::true] /\
 C.fit (Fuint 5) (Store.acc 3344%num p)=zeros 5 /\
 CSRPortQueuePush.CSRPortQueuePush.decoded CSRPortQueueRead.CSRPortQueueRead.Immediate true p=
 RFJointFormat.value (RFJointCIBytes.form (row_data r)) (Store.acc 19145%num s) /\
 RFJointCIFlags.granted (name (row_data r)) s.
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
 have [Kind Pair]:=RFJointCIKind.shaped packet k K Row Pat Away Ok.
 have Idx:=RFJointCIPorts.ports snap k K Row Live G.
 have [One Two]:=RFJointCISelectors.tags packet k K Row Pat.
 have [L [A [R0 [B Path]]]]:=RFJointCIBytes.packet packet (sink k) _ Kind Pair One Two.
 have Imm:=RFJointPacket.packet packet true _ Path.
 rewrite (CSRPortDecoderPaths.CSRPortDecoderPaths.word_value packet true) in Imm.
 have T:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ coverage K.
 have Label:=elimT eqP (elimT implyP T Row).
 rewrite Id Idx. split;first exact L. split;first by rewrite Eq.
 split;first exact R0. split;first exact B. split.
 - rewrite Eq. exact (Logic.eq_trans Imm
    (f_equal (RFJointFormat.value (RFJointCIBytes.form (sink k))) (RFJointWBSource.shrink (Store.acc 83858%num p)))).
 - apply (RFJointCIFlags.literal snap _ Live). by rewrite -Label.
Qed.
Print Assumptions actual.
End RFJointCIRouting.
