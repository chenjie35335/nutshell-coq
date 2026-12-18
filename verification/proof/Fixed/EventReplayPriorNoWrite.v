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
From NutFixed Require Import RFPortJointTicket RFPortJointDestination RFPortJointDestFull RFPortJointDestPrime
 RFPortJointDestinationCode RFPortJointDestinationPick RFPortJointSignature RFPortJointSignatureFlags
 RFPortJointSignatureOne RFPortJointSignaturePort RFPortJointDispatch RFPortJointActive RFPortStorage ForwardNodes.
From NutFixed Require Import RFPortJointDestinationISA RFPortJointOffRows RFPortJointNonwriter
 EventReplaySelectors EventReplayFlags EventPortSources EventPortVector.
Module EventReplayPriorNoWrite.
Import RFJointTicket RFJointDestination RFJointSignatureOne RFJointSignature
 EventPortVector.EventPortVector EventPortSources.EventPortSources.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Lemma keys : 53958%num \in map gate RFJointNonwriter.others /\ 59878%num \in map gate RFJointNonwriter.others.
Proof. vm_compute;split;reflexivity. Qed.
Section Current.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation y:=(C.current_values st).
Lemma blocked k a:List.In a columns -> is_zero (Store.acc (gate a) y)=false ->
 k \in map gate RFJointNonwriter.others -> is_zero (Store.acc k y)=true.
Proof.
 move=> K X I.
 have [b [Eq B]]:=proj1 (List.in_map_iff gate RFJointNonwriter.others k) (N.mem_to_list_in _ _ I).
 subst k. exact (RFJointOffRows.excluded snap a b K B X).
Qed.
Theorem none:b3 (physical y)=true ->
 writer y=None /\ rd y (RFJointDestinationISA.format y)=0.
Proof.
 move=> Break.
 unfold RFJointDestinationISA.format,writer.
 case E:(List.find (active y) writes)=>[r|]; last by split.
 have [M Hit]:=@List.find_some _ _ _ _ E.
 have [k [K [_ Selected]]]:=RFJointDestinationCode.cause r M.
 have X:=negbTE (elimT allP Hit _ Selected).
 have A:=blocked _ _ K X (proj1 keys).
 have B:=blocked _ _ K X (proj2 keys).
 change (~~is_zero (Store.acc 65822%num y)=true) in Break.
 rewrite (EventReplayFlags.breakpoint_source snap) /EventReplayFlags.breakpoint /EventReplaySelectors.choose A B in Break.
 by case:(is_zero (Store.acc 11610%num y)) in Break.
Qed.
End Current.
Print Assumptions none.
End EventReplayPriorNoWrite.
