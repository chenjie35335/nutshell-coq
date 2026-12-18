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
From NutFixed Require Import RFPortJointDispatch RFPortJointWindow RFPortJointThree
 RFPortJointSelectedAddress RFPortJointCSR RFPortJointOldState RFPortJointWriteAtEX CSRPortPlainRead.
Module RFJointPlainRequest.
Import CSRPortPlainRead.CSRPortPlainRead.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Definition ordinary e u w (past:seq Store.t) :=
 match past with
 | [::]=>False
 | x::_=>exists k r,
   selected e u=Some (RFJointCSR.output k) /\
   Store.acc 8279%num w=from_nat 3 3 /\
   Store.acc 19671%num u=from_nat 12 (number r) /\
   Store.acc 8366%num x<>zeros 7
 end.
Definition requests base loads effects:=RFJointOldState.guarded
 (RFJoint.union base (RFJoint.union loads (RFJoint.union RFJointOldState.remainder ordinary))) effects.
Theorem reduce base loads effects choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJointDispatch.single choices inputs (requests base loads effects) ->
 RFJointDispatch.single choices inputs (RFJointOldState.guarded (RFJointOldState.requests base loads) effects).
Proof.
 move=> Run Ledger start xs states u w x older rest Init Seq Log Valid Fire Own EX.
 have [f [Common Route]]:=Ledger _ _ _ _ _ _ _ _ Init Seq Log Valid Fire Own EX.
 exists f. split;first exact Common.
 move=> lane In Index Hit Mode Prior.
 have [A|[B|[Csr|Old]]]:=Route lane In Index Hit Mode Prior.
 - left. exact A.
 - right. left. exact B.
 - right. right. left. exact Csr.
 right. right. right.
 have [k [r [Sel [Unit [Adr Nonzero]]]]]:=Old.
 have Aligned:=RFJointSelectedAddress.aligned _ _ _ _ _ _ _ _ _ _ _ lane k Run Init Seq Log Sel Nonzero.
 have [p [prev [a [s0 [b [s1 [c [v [wv [uv [X [W [U Other]]]]]]]]]]]]]:=
   RFJointThree.window _ _ _ _ _ _ _ _ _ _ Seq Log.
 have [_ Writes]:=RFJointWriteAtEX.actual v wv uv (index lane) ltac:(rewrite -U;exact Valid).
 rewrite -W -X in Writes.
 exists k,r. exact (conj Sel (conj (Logic.eq_trans (Logic.eq_sym Writes) Hit)
  (conj Unit (conj Adr (Logic.eq_trans Aligned Adr))))).
Qed.
Print Assumptions reduce.
End RFJointPlainRequest.
