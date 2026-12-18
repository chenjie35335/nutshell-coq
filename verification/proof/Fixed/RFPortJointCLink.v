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
From NutFixed Require Import RFPortJointKindInverse.
From NutFixed Require Import RFPortJointGuardLink RFPortJointNoWriter RFPortJointDestinationCode
 RFPortJointSignature RFPortJointWBEncoding RFPortJointWBWidth RFPortJointDiscard RFPortJointZeroFormat.
From NutFixed Require Import RFPortJointNoDestination RFPortJointGateForward RFPortJointGuardedWriter.
From NutFixed Require Import RFPortJointReportRows RFPortJointReportStep RFPortJointGateReject RFPortJointKindBudget RFPortJointCompactZero.
From NutFixed Require Import RFPortJointStackGate RFPortJointReportClass RFPortJointKindClass.
From NutFixed Require Import RFPortJointHintMask CSRPortDecoderTable ForwardNodes.
From NutFixed Require Import RFPortJointCLinkGate RFPortJointWBSkip RFPortJointSignatureMask.
Module RFJointCLink.
Import RFJointNoDestination RFJointSignatureOne RFJointSignature RFJointTicket RFJointKindClass.
Definition compatible n d r z:=
 (size (query r)==64) && (size (query z)==64) &&
 (low n (query r)==low n (query z)) &&
 (high d (query r)==high d (query z)) &&
 (RFJointKindClass.literal r==RFJointKindClass.literal z).
Lemma tighten word r z n d:n+5+d=64 ->
 compatible n d r z -> RFJointKindInverse.matched word r ->
 high 5 (low (n+5) word)=zeros 5 -> RFJointKindInverse.matched word z.
Proof.
 move=> Sum /andP[/andP[/andP[/andP[/eqP A /eqP B] /eqP C] /eqP D] /eqP L] M Z.
 change (RFJointKindClass.literal z=low 64 (andB word (query z))).
 rewrite -L -(RFJointHintMask.strengthen n d _ _ Sum A B C D word Z).
 exact M.
Qed.
Definition code r:=nth r CSRPortDecoderTable.CSRPortDecoderTable.aKind 92.
Definition call r:=compatible 7 52 r (code r) && force_zero (code r) &&
 has (fun k=>RFJointCLinkGate.same_bits r k && (gate k==56219%num)) columns.
Definition tag row:=row_flags row==[::56219%num;56233%num].
Lemma table:has tag writes.
Proof. vm_compute;reflexivity. Qed.
Lemma hit:ForwardNodes.CSRRead.hit 56233%num
 (@Eprim_binop VarOrder.T (Bcomp Bneq) (lit [::true]) (lit [::false])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes columns.
Theorem link {choices phase states state te} (snap:S.snapshot choices phase states state te) word r:
 let s:=C.current_values state in
 Store.acc 19145%num s=low 32 word -> writer s=None ->
 RFJointKindInverse.matched word r -> call r -> RFJointDiscard.discarded word.
Proof.
 move=> s Eq No M /andP[/andP[Compat Force] Gates].
 case Z:(extract 11 7 (Store.acc 19145%num s)==zeros 5).
 - have Field:=eqP Z. rewrite Eq (RFJointWBEncoding.field _ 11 7 Logic.eq_refl) in Field.
   exact (RFJointKindClass.zero _ _ (tighten word r (code r) 7 52 Logic.eq_refl Compat M Field) Force).
 have [k [K /andP[Match /eqP G]]]:=witness _ _ _ Gates.
 have [a [A /eqP Tags]]:=witness _ _ _ table.
 have NZ:extract 11 7 (Store.acc 19145%num s)<>zeros 5:=elimF eqP Z.
 have Fired:=RFJointCLinkGate.hit snap _ _ _ K M Match Eq NZ. rewrite G in Fired.
 have Alive:Store.acc 56233%num s=[::true]:=
    proj2 (ForwardNodes.CSRRead.read snap _ _ hit Logic.eq_refl).
 have Off:=RFJointNoWriter.absent s a No A.
 unfold RFJointDestination.active in Off. rewrite Tags /= Fired Alive in Off. discriminate.
Qed.
Print Assumptions link.
End RFJointCLink.
