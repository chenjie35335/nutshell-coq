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
Module RFJointDestinationISA.
Import RFJointTicket RFJointDestination RFJointDestinationPick RFJointDestinationCode RFJointSignatureOne.
Definition shape r:=
 match row_destination r with
 | Some d=>if d==19664%num then Full else if prime (key r)==Some (4,2) then PrimeLow else PrimeHigh
 | None=>if row_fixed_destination r==1 then Link else Stack
 end.
Definition format s:=if writer s is Some r then shape r else NoneWritten.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes full prime.
Section Live.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem routed r:List.In r writes -> active s r -> destination s r=rd s (shape r).
Proof.
 move=> R On. have Code:=decode r R.
 have [k [K [Tag Selected]]]:=RFJointDestinationCode.cause r R.
 have X:=negbTE (elimT allP On _ Selected).
 have Rule:forall x,eligible x -> ForwardNodes.CSRRead.enabled s x=(x==key r).
 { move=> x H. rewrite Tag. exact (RFJointSignatureFlags.selected snap k x K X H). }
 unfold form in Code. unfold destination,shape.
 case:(row_destination r)=>[d|] in Code |- *.
 - case E:(d==19664%num) in Code |- *.
   + by rewrite (full_value s (key r) Rule) (eqP Code).
   + rewrite (prime_value s (key r) Rule).
     case H:(prime (key r)==Some (4,2)) in Code |- *.
     * by rewrite (elimT eqP H).
     * move/orP:Code=>[Bad|/eqP Eq];first discriminate. by rewrite Eq.
 - case E:(row_fixed_destination r==1) in Code |- *.
   + exact (elimT eqP E).
   + move/orP:Code=>[Bad|/eqP Eq];first discriminate. exact Eq.
Qed.
Theorem from_instruction:RFJointSignaturePort.register s (format s).
Proof.
 unfold RFJointSignaturePort.register,format,writer.
 case E:(List.find (active s) writes)=>[r|];last reflexivity.
 have [M Hit]:=@List.find_some _ _ _ _ E.
 exact (routed r M Hit).
Qed.
End Live.
Print Assumptions from_instruction.
End RFJointDestinationISA.
