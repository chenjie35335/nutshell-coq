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
From NutFixed Require Import FixedCSRCommon FixedCSRReadResult CSRPortOpcode CSRPortData CSRPortALU CSRPortTransaction CSRPortPlainIdle.
From NutFixed Require Import CheckerSnapshot FixedCSRAllowed FixedCSRPermit FixedCSRPresence FixedCSRImplemented.
From NutFixed Require Import RFPortJointCatalog RFPortJointAccess RFPortJointRoster.
From NutFixed Require Import RFPortJointScope RFPortJointAdditional RFPortJointVisible
 RFPortJointEight CSRPortIRQFields CSRPortIRQPolicy CSRPortGuardMasks.
Module RFJointCSRBranch.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Definition masked x r:=nth false (RFJointEight.prior_value (RFJointEight.Trap r) x)
 (CSRPortGuardMasks.CSRPortGuardMasks.bit r).
Definition pending x u:=
 RFJointScope.remaining (Store.acc 19671%num u) \/
 exists r,Store.acc 19671%num u=RFJointEight.addr (RFJointEight.Trap r) /\ masked x r=true.
Definition shape x :=
 CSRPortIRQPolicy.CSRPortIRQPolicy.machine (CSRPortData.CSRPortData.read x 76585%num) /\
 CSRPortIRQPolicy.CSRPortIRQPolicy.machine (CSRPortData.CSRPortData.read x 76587%num).
Lemma classify {choices phase states state te}
 (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te) k e w x older:
 let u:=C.current_values state in
 selected e u=Some (RFJointAccess.output k) ->shape x ->
 RFJointVisible.known e u w (x::older) \/ RFJointAdditional.known e u w (x::older) \/ pending x u.
Proof.
 move=> u Sel [IE IP].
 have [_ [Seen|Rest]]:=RFJointScope.classify snap k e Sel.
 - have [[a|b|i|r] Eq]:=Seen.
   + left. exists k. split;first exact Sel. left. exists a. exact Eq.
   + left. exists k. split;first exact Sel. right. exists b. exact Eq.
   + right. left. exists k,(RFJointAdditional.Identifier i).
     exact (conj Sel (conj Eq Logic.I)).
   + right. destruct r as [v|t|p].
     * left. exists k,(RFJointAdditional.Banked (RFJointEight.View v)).
       exact (conj Sel (conj Eq Logic.I)).
     * case Bit:(masked x t).
       -- right. right. exists t. exact (conj Eq Bit).
       -- left. exists k,(RFJointAdditional.Banked (RFJointEight.Trap t)).
          exact (conj Sel (conj Eq Bit)).
     * left. exists k,(RFJointAdditional.Banked (RFJointEight.IRQ p)).
       split;first exact Sel. split;first exact Eq.
       destruct p; [exact Logic.I|exact IE|exact IP|exact IP].
 - right. right. left. exact Rest.
Qed.
Print Assumptions classify.
End RFJointCSRBranch.
