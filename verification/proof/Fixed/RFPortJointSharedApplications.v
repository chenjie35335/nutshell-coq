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
From NutFixed Require Import RFPortJointSharedOwner RFPortJointVisible.
Module RFJointSharedVisible.
Import RFJointVisible.
Import LoRunPrefixSamples.LoRunPrefixSamples CSRPortUniform.CSRPortUniform.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Theorem reduce base loads effects choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJointSharedOwner.owners choices inputs ->
 anchors choices inputs effects ->
 RFJointDispatch.single choices inputs (requests base loads effects) ->
 RFJointDispatch.single choices inputs (RFJointPlainRequest.requests base loads effects).
Proof.
 move=> Run Owners Connected Ledger start xs states u w x older rest Init Seq Log Valid Fire Own EX.
 have [f [Common Route]]:=Ledger _ _ _ _ _ _ _ _ Init Seq Log Valid Fire Own EX.
 exists f. split;first exact Common.
 move=> lane In Index Hit Mode Prior.
 have [A|[B|[[_ Csr]|Old]]]:=Route lane In Index Hit Mode Prior.
 - left. exact A.
 - right. left. exact B.
 - right. right. left. exact Csr.
 right. right.
 have [k [Sel Addr]]:=Old.
 have [Warm [Unit NZ]]:=RFJointSharedOwner.recovered _ _ _ _ _ _ _ _ _ _ _ lane k
   Run Owners Init Seq Log In Sel Fire.
 case:Addr=>[[p Adr]|[r Adr]].
 - right. exists k,p. exact (conj Sel (conj Unit (conj Adr NZ))).
 left. split.
 - move=> p. rewrite Adr. exact (distinct r p).
 have Aligned:=RFJointSelectedAddress.aligned _ _ _ _ _ _ _ _ _ _ _ lane k Run Init Seq Log Sel NZ.
 have [p [prev [a [s0 [b [s1 [c [v [wv [uv [X [W [U [Full [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
   RFJointThree.window _ _ _ _ _ _ _ _ _ _ Seq Log.
 have Link:=Connected r _ _ _ _ _ _ _ _ _ Init Full Exec Ev Ew Tail Prior.
 have Source:=RFJointUniform.source v wv uv r Link ltac:(rewrite -X;exact Warm) Eu
   ltac:(rewrite -U;exact Adr) ltac:(rewrite -X Aligned;exact Adr) ltac:(rewrite -U;exact Mode).
 rewrite -U -X in Source.
 exact (RFJointCSR.commit _ _ _ _ k x Sel Hit Own Unit Source).
Qed.
Print Assumptions reduce.
End RFJointSharedVisible.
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
From NutFixed Require Import RFPortJointSharedOwner RFPortJointCovered.
Module RFJointSharedCovered.
Import RFJointCovered.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Theorem reduce base loads effects choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJointSharedOwner.owners choices inputs ->
 CSRPortAllPrior.CSRPortAllPrior.rules choices effects inputs ->
 RFJointDispatch.single choices inputs (requests base loads effects) ->
 RFJointDispatch.single choices inputs (RFJointVisible.requests base loads effects).
Proof.
 move=> Run Owners All Ledger start xs states u w x older rest Init Seq Log Valid Fire Own EX.
 have [f [Common Route]]:=Ledger _ _ _ _ _ _ _ _ Init Seq Log Valid Fire Own EX.
 exists f. split;first exact Common.
 move=> lane In Index Hit Mode Prior.
 have [A|[B|[[_ Csr]|[New|Old]]]]:=Route lane In Index Hit Mode Prior.
 - by left.
 - by right;left.
 - by right;right;left.
 - right. right. left.
   have [k [z [Sel [Adr Bound]]]]:=New.
   split;first by move=> r; rewrite Adr;exact (RFJointAdditional.distinct z r).
   split;first by move=> p; rewrite Adr;exact (RFJointAdditional.different z p).
   have [Warm [Unit NZ]]:=RFJointSharedOwner.recovered _ _ _ _ _ _ _ _ _ _ _ lane k
     Run Owners Init Seq Log In Sel Fire.
   have Aligned:=RFJointSelectedAddress.aligned _ _ _ _ _ _ _ _ _ _ _ lane k Run Init Seq Log Sel NZ.
   have Source:=RFJointAdditional.source effects choices inputs result start xs states u w x older rest z
     Run All Init Seq Log Prior Warm Aligned Mode Adr Bound.
   exact (RFJointCSR.commit _ _ _ _ k x Sel Hit Own Unit Source).
 - by right;right;right.
Qed.
Print Assumptions reduce.
End RFJointSharedCovered.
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
From NutFixed Require Import RFPortJointSharedOwner RFPortJointInterior.
Module RFJointSharedInterior.
Import RFJointInterior.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Theorem reduce base loads effects choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJointSharedOwner.owners choices inputs ->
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
 have [Warm _]:=RFJointSharedOwner.recovered _ _ _ _ _ _ _ _ _ _ _ lane k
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
End RFJointSharedInterior.
From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import FixedNutCoreModel RFPortJoint RFPortJointVisible RFPortJointCSROwner
 RFPortJointPlainRequest RFPortJointDispatch RFPortJointOldState CSRPortAllPrior CSRPortUniform.
From NutFixed Require Import RFPortJointSharedOwner RFPortJointVisiblePrior.
Module RFJointSharedVisiblePrior.
Import RFJointVisiblePrior.
Theorem reduce base loads effects choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJointSharedOwner.owners choices inputs ->
 CSRPortAllPrior.CSRPortAllPrior.rules choices effects inputs ->
 RFJointDispatch.single choices inputs (RFJointVisible.requests base loads effects) ->
 RFJointDispatch.single choices inputs (RFJointOldState.guarded (RFJointOldState.requests base loads) effects).
Proof.
 move=> Run Owners All Ledger.
 have Prior:=previous _ _ _ _ Run All.
 exact (RFJointPlainRequest.reduce _ _ _ _ _ _ Run
    (RFJointSharedVisible.reduce _ _ _ _ _ _ Run Owners Prior Ledger)).
Qed.
Print Assumptions reduce.
End RFJointSharedVisiblePrior.
From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import FixedNutCoreModel RFPortJoint RFPortJointDispatch RFPortJointLoadCW
 RFPortJointLoadPolicy RFPortJointLoadDispatch RFPortJointLoadIdle RFPortJointIdleHistory.
From NutFixed Require Import RFPortJointOldState RFPortJointVisiblePrior RFPortJointCovered
 RFPortJointInterior RFPortJointCSROwner CSRPortAllPrior.
From NutFixed Require Import RFPortJointSharedOwner RFPortJointApplications.
Module RFJointSharedApplications.
Import RFJointApplications.
Theorem reduce base effects choices inputs result :
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 RFJointSharedOwner.owners choices inputs ->
 CSRPortAllPrior.CSRPortAllPrior.rules choices effects inputs ->
 RFJointDispatch.single choices inputs (requests base effects) ->
 RFJointDispatch.single choices inputs (RFJointOldState.guarded
   (RFJointOldState.requests base RFJointLoadCW.loads) effects).
Proof.
 move=> Run Along Owners All Ledger.
 have Response:=RFJointIdleHistory.requests base RFJointInterior.csr effects choices inputs Along Ledger.
 have Load:=RFJointLoadPolicy.reduce base RFJointInterior.csr effects choices inputs result Run Response.
 have Common:=RFJointSharedInterior.reduce base RFJointLoadCW.loads effects choices inputs result Run Owners All Load.
 have Rest:=RFJointSharedCovered.reduce base RFJointLoadCW.loads effects choices inputs result Run Owners All Common.
 exact (RFJointSharedVisiblePrior.reduce base RFJointLoadCW.loads effects choices inputs result Run Owners All Rest).
Qed.
Print Assumptions reduce.
End RFJointSharedApplications.
