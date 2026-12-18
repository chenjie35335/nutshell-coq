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
Module RFJointWBResult.
Import RFJointTicket RFJointSignatureOne RFJointDestinationISA.
Lemma nop_rd:all (fun r=>(row_data r!=62099%num) || (row_destination r==Some 19664%num)) writes.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Theorem required {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let s:=C.current_values st in rd s (RFJointDestinationISA.format s)<>0 ->
 Store.acc 19145%num s<>zeros 32 /\ Store.acc 19145%num s<>from_nat 32 19.
Proof.
 move=> s. unfold RFJointDestinationISA.format,writer.
 case E:(List.find (RFJointDestination.active s) writes)=>[r|];last by move=> Bad;exfalso;apply Bad.
 move=> NZ. have [R Hit]:=@List.find_some _ _ _ _ E.
 have [k [K [Eq G]]]:=RFJointSignatureOne.cause r R Hit.
 have [Z Nop]:=RFJointWBNonzero.live snap k K G.
 split;first exact Z. move=> Instr. apply NZ.
 have Id:row_data r=62099%num:=Logic.eq_trans Eq (Nop Instr).
 have Test:=N.all_list_member _ _ _ _ nop_rd R.
 rewrite Id eqxx /= in Test. rewrite /shape (eqP Test) eqxx.
 change (to_nat (extract 11 7 (Store.acc 19145%num s))=0).
 rewrite Instr. reflexivity.
Qed.
Print Assumptions required.
End RFJointWBResult.
