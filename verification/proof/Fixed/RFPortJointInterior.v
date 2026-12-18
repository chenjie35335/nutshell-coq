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
From NutFixed Require Import RFPortJointCSROwner RFPortJointUniform RFPortJointPlainRequest
 CSRPortStored CSRPortUniform.
From NutFixed Require Import RFPortJointAdditional RFPortJointVisible CSRPortAllPrior.
From NutFixed Require Import RFPortJointAccess RFPortJointCovered RFPortJointIRQHistory RFPortJointCSRBranch.
Module RFJointInterior.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
(* An intermediate subdivision. The complementary pending cases still
   need separate semantics. No read-value equality is required here. *)
Definition csr e u (_:Store.t) (past:seq Store.t) :=
 exists k x older, past=x::older /\ selected e u=Some (RFJointAccess.output k) /\
                   ~ RFJointCSRBranch.pending x u.
Definition requests base loads effects:=RFJointOldState.guarded (RFJoint.union base (RFJoint.union loads csr)) effects.
Theorem reduce base loads effects choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJointCSROwner.owners choices inputs ->
 CSRPortAllPrior.CSRPortAllPrior.rules choices effects inputs ->
 RFJointDispatch.single choices inputs (requests base loads effects) ->
 RFJointDispatch.single choices inputs (RFJointCovered.requests base loads effects).
Proof.
 move=> Run Owners All Ledger start xs states u w x older rest Init Seq Log Valid Fire Own EX.
 have [f [Common Route]]:=Ledger _ _ _ _ _ _ _ _ Init Seq Log Valid Fire Own EX.
 exists f. split;first exact Common.
 move=> lane In Index Hit Mode Prior.
 have [A|[B|[k [y [tail [Eq [Sel Clear]]]]]]]:=Route lane In Index Hit Mode Prior.
 - by left.
 - by right;left.
 injection Eq as X Y. subst y tail.
 have [Warm _]:=RFJointCSROwner.recovered _ _ _ _ _ _ _ _ _ _ _ lane k
     Run Owners Init Seq Log In Sel Fire.
 have Shape:=RFJointIRQHistory.actual effects choices inputs result start xs states u w x older rest
             Run All Init Seq Log Prior Warm.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst u. right. right. right.
 have [Old|[New|Other]]:=RFJointCSRBranch.classify (RFStorage.snapshot uv) k lane w x older Sel Shape.
 - by right.
 - by left.
 - exact (False_ind _ (Clear Other)).
Qed.
Print Assumptions reduce.
End RFJointInterior.
