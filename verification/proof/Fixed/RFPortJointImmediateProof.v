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
From NutFixed Require Import RFPortJointRecognized RFPortJointImmediateTags RFPortJointImmediateSlot
 RFPortJointImmediateALU RFPortJointOperands RFPortJointWide RFPortJointGranted RFPortJointGrant RFPortJointLoadGrant
 RFPortJointI CSRPortLoggedPacket.
Module RFJointImmediateProof.
Import RFJointImmediateTags.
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
 RFJointWide.rules lane u w (x::older).
Proof.
 move=> Init Log Valid Fire Own Front In Id Writer Sel Hit RR Earlier.
 have NZ:RFJointTicket.rd u (RFJointDestinationISA.format u)<>0
   by rewrite -Id;exact (RFJointTicket.nonzero lane In).
 unfold RFJointRecognized.fronts in Front. rewrite (introF eqP NZ) in Front.
 have [FU [ALU [Right [issue [Issued [K A]]]]]]:=RFJointImmediateSlot.decoded choices inputs start xs states u w x older row Init Log Valid Fire NZ Writer RR (proj2 Front).
 have Hazard:=RFJointGranted.actual choices _ start xs states u w x older false Init Log Valid.
 have [stalls [tail [Cut Empty]]]:=CSRPortLoggedPacket.CSRPortLoggedPacket.latest _ _ Issued.
 have Need:RFJointOperands.issued false u w [::] x older.
 { exists stalls,issue,tail. split;first exact Cut. split;first exact Issued.
   split;first exact K. split.
   - change (to_nat (Store.acc 8499%num issue)=to_nat (Store.acc 26367%num u)). by rewrite A.
   - exact (conj (RFJointLoadGrant.running _ _ Hit) (RFJointGrant.issued _ _ _ Hazard _ _ _ Cut Empty Issued)). }
 have Left:Store.acc 30773%num u=Store.acc 76117%num x:=
   RFJointOperands.operand old Checked choices _ start xs states u w [::] x older false false Init Log Earlier Need.
 have [px [sx AtX]]:=RFProduct.suffix _ _ _ _ _ Log [::u;w] (x::older) Logic.eq_refl.
 have [p [s [i [v [_ [_ [st [te [Snap Eq]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ AtX.
 have [pp [sp [ip [uv [_ [_ [stp [te1 [Snap1 Eq1]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have Fit:C.fit (Fuint 64) (Store.acc 76117%num x)=Store.acc 76117%num x.
 { have H:=RFJointBus.value Snap false false. cbn zeta in H. rewrite Eq in H.
   change (Store.acc 76117%num x=low 64 (Store.acc 8356%num x)) in H.
   by rewrite H ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low. }
 have Alias:=RFJointI.alias Snap1. rewrite Eq1 in Alias.
 exact (RFJointImmediateALU.accepts _ _ _ _ _ _ (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ RR)
   Sel Hit Own FU ALU Left Right Fit Alias).
Qed.
Print Assumptions actual.
End RFJointImmediateProof.
