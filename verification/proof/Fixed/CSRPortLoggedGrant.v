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
From NutFixed Require Import RFPortStorage RFPortCSRHistory CSRPortHistoryExtras.
From NutFixed Require PCPortQueue RFPortForwardQueueRead RFPortForwardQueuePush RFPortForwardQueueStep.
From NutFixed Require Import RFPortForwardDecode RFPortCSRInputs 
 RFPortForwardQueueFields RFPortForwardSchedule.
From NutFixed Require CSRPortOpcode CSRPortDecoderPaths CSRPortDecoderFault CSRPortDecoderOverride
 CSRPortOperands CSRPortDecode CSRPortQueueRead CSRPortQueuePush CSRPortRS1Prior.
From NutFixed Require Import CSRPortNonzero CSRPortLoggedPacket CSRPortLoggedIssue RFPortForwardHazard.
Module CSRPortLoggedGrant.
Import RFPortForwardQueueRead.RFPortForwardQueueRead RFPortForwardQueuePush.RFPortForwardQueuePush
 CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderFault.CSRPortDecoderFault.
From NutFixed Require Import CSRPortMasterPath CSRPortResetFacts CSRPortTransaction CSRPortOwnedOperation.
Lemma reset_path :
 chain S.table S.base regs 1 8544%num 2%num [::93924;102334].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
(* The low 32-bit instruction contains the same rs1 field through every
   64-bit queue and execution capture. *)
Lemma projection x :
 extract 19 15 (C.fit (Fuint 64) (C.fit (Fuint 64) x))=extract 19 15 x.
Proof.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /extract.
 by rewrite !(low_low _ (Logic.eq_refl true : 20<=64)).
Qed.
Lemma packet {choices phase states st te} (snap:S.snapshot choices phase states st te) p op :
 let s:=C.current_values st in
 pattern op (Store.acc (word p) s) -> C.fit (Fuint 7) (CSRPortQueuePush.CSRPortQueuePush.decoded CSRPortQueueRead.CSRPortQueueRead.Op p s) <> zeros 7 ->
 decoded Kind1 p s=[::false] /\
 decoded Src1 p s=CSRPortDecode.CSRPortDecode.immediate (C.fit (Fuint 64)
  (CSRPortQueuePush.CSRPortQueuePush.decoded CSRPortQueueRead.CSRPortQueueRead.Instruction p s)).
Proof.
 move=> s Code Operating.
 have [Kind _]:=CSRPortNonzero.CSRPortNonzero.operating snap p op Code Operating.
 have [K I]:=RFForwardDecode.packet snap p Kind (RFCSRInputs.bottom op _ Code).
 change (C.fit (Fuint 1) (Store.acc (if p then 3349%num else 2921%num) s)=[::false] /\
  C.fit (Fuint 5) (Store.acc (if p then 3345%num else 2913%num) s)=CSRPortDecode.CSRPortDecode.immediate (C.fit (Fuint 64)
  (CSRPortQueuePush.CSRPortQueuePush.decoded CSRPortQueueRead.CSRPortQueueRead.Instruction p s))).
 rewrite (word_value snap p) /CSRPortDecode.CSRPortDecode.immediate.
 change (Store.acc (if p then 3349%num else 2921%num) s=[::false]) in K.
 change (Store.acc (if p then 3345%num else 2913%num) s=extract 19 15 (Store.acc (word p) s)) in I.
 rewrite K I. split;first reflexivity.
 change (C.fit (Fuint 5) (extract 19 15 (Store.acc (word p) s))=C.fit (Fuint 5) (extract 19 15 (C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc (word p) s))))).
 by rewrite projection.
Qed.
Theorem source choices start xs final x past issue f pkt p op :
 logged choices start xs final (x::past) ->
 RFCSRIssue.issued past=Some issue -> RFCSRPush.issued f past=Some (pkt,p) ->
 Store.acc 312%num issue=PCPortQueue.PCPortQueue.index f ->
 pattern op (Store.acc (word p) pkt) -> C.fit (Fuint 7) (CSRPortQueuePush.CSRPortQueuePush.decoded CSRPortQueueRead.CSRPortQueueRead.Op p pkt) <> zeros 7 ->
 Store.acc 8503%num issue=[::false] /\ Store.acc 8499%num issue=CSRPortOperands.CSRPortOperands.index x.
Proof.
 move=> Log Issued Push Pos Code Operating.
 have [px [sx [ix [v [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log. subst x.
 have [Ex _]:=IssuePorts.ports _ _ _ _ _ _ _ _ _ v Tail Issued.
 have [phase [st [te [states [snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
  (RFCSRInstruction.issued _ _ _ _ Push) _ _ Tail. subst pkt.
 have [K I]:=packet snap p op Code Operating.
 have F:=RFForwardFields.fields choices start _ _ _ _ _ Issued Push Pos _ _ Tail.
 have D:=RFLoadDispatch.fields choices start _ _ _ _ _ Issued Push Pos _ _ Tail CSRPortQueueRead.CSRPortQueueRead.Instruction.
 cbn [CSRPortQueueRead.CSRPortQueueRead.output] in D.
 split; first exact (Logic.eq_trans (F Kind1) K).
 rewrite /CSRPortOperands.CSRPortOperands.index Ex /IssuePorts.inst D.
 exact (Logic.eq_trans (F Src1) I).
Qed.

Print Assumptions source.
End CSRPortLoggedGrant.
