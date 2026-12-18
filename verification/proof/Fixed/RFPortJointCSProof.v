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
From NutFixed Require Import RFPortJointBus RFPortJointCycle RFPortJointActive.
From NutFixed Require Import RFPortJointTicket RFPortJointWindow.
From NutFixed Require Import RFPortJointDispatch RFPortJointDestination RFPortJointSignatureOne RFPortJointSignatureWinner.
From NutFixed Require Import RFPortJointWBResolution RFPortJointSignaturePort RFPortJointDestinationISA.
From NutFixed Require Import CSRPortHistoryExtras RFPortJointWBChoice RFPortJointPCOrigin RFPortJointWBSource
 RFPortJointWBDispatch CSRPortDecoderFault RFPortCSRHistory.
From NutFixed Require Import RFPortJointRecognized RFPortJointCSKind RFPortJointCSSlot
 RFPortJointCSWitness RFPortJointCSOwner RFPortJointCSPorts RFPortJointCIExecute
 RFPortJointRouted RFPortJointOperands RFPortJointImmediateOps RFPortJointGranted RFPortJointGrant RFPortJointLoadGrant CSRPortLoggedPacket.
From NutFixed Require Import RFPortJointFormat RFPortCLUIEffect.
Module RFJointCSProof.
Import RFJointCSKind.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Theorem actual old (Checked:RFJoint.proved old) choices inputs start xs states u w x older lane row :
 ProtocolRun.initial_run choices inputs start ->
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u -> RFJointActive.fired x ->
 RFCommit.owner (x::older)=Some x ->
 RFJointRecognized.fronts u x older ->
 List.In lane lanes -> index lane=RFJointTicket.rd u (RFJointDestinationISA.format u) ->
 RFJointSignatureOne.writer u=Some row -> selected lane u=Some (row_data row) ->
 wrote (index lane) w=true -> row_data row \in outputs ->
 RFJointCycle.all_before old (w::x::older) ->
 RFJointImmediateOps.rules lane u w (x::older).
Proof.
 move=> Init Log Valid Fire Own Front In Id Writer Sel Hit RR Earlier.
 have NZ:RFJointTicket.rd u (RFJointDestinationISA.format u)<>0
   by rewrite -Id;exact (RFJointTicket.nonzero lane In).
 unfold RFJointRecognized.fronts in Front. rewrite (introF eqP NZ) in Front.
 have [FU [ALU MDU]]:=RFJointCSSlot.decoded choices inputs start xs states u w x older row Init Log Valid Fire NZ Writer RR (proj2 Front).
 have [Right [issue [Issued [K A]]]]:=RFJointCSOwner.decoded choices inputs start xs states u w x older row Init Log Valid NZ Writer RR (proj2 Front).
 have [Zero [a [Op [Known Addr]]]]:=RFJointCSWitness.witness _ u (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ RR).
 rewrite Zero in FU.
 have [qi [f [pkt [n [src [Role Raw]]]]]]:=RFJointWBSource.origin _ _ _ _ _ _ _ _ _ Init Log Valid NZ.
 have Size:size (Store.acc 19145%num u)=32 by rewrite Raw size_low.
 have Hazard:=RFJointGranted.actual choices _ start xs states u w x older false Init Log Valid.
 have [stalls [tail [Cut Empty]]]:=CSRPortLoggedPacket.CSRPortLoggedPacket.latest _ _ Issued.
 have Need:RFJointRouted.issued a false u w [::] x older.
 { split;first exact Known. rewrite Addr. exists stalls,issue,tail. split;first exact Cut. split;first exact Issued.
   split;first exact K. split.
   - change (to_nat (Store.acc 8499%num issue)=to_nat (RFJointCSPorts.index (row_data row) u)). by rewrite A.
   - exact (conj (RFJointLoadGrant.running _ _ Hit) (RFJointGrant.issued _ _ _ Hazard _ _ _ Cut Empty Issued)). }
 destruct Op as [Direct|[Out [Tag [Origin Form]]]].
 - exact (RFJointCIExecute.actual old Checked choices _ start xs states u w x older lane _ _ _ _
   Init Log Earlier Direct Sel Hit Own FU ALU Need Size (Logic.eq_sym Right)).
 - rewrite Out in Sel. rewrite Tag in ALU. rewrite Origin in Need. rewrite Form in Right.
   have X0:=RFJointBus.bus choices _ start xs states u w [::] x older false false 0 Init Log (proj2 Need).
   right. right. apply (RFCLUI.commit _ _ _ _ x Sel Hit Own FU ALU). left.
   exact (conj X0 (Logic.eq_sym Right)).
Qed.
Print Assumptions actual.
End RFJointCSProof.
