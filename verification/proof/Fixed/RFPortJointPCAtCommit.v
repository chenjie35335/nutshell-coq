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
From NutFixed Require Import RFPortStorage RFPortCSRHistory CSRPortHistoryExtras.
From NutFixed Require PCPortQueue RFPortForwardQueueRead RFPortForwardQueuePush RFPortForwardQueueStep.
From NutFixed Require Import RFPortJointPCDual PCPortRegisters CSRPortQueuePush.
From NutFixed Require Import RFPortJointPCFetch CSRPortFrontendRoute FrontendPCTransport.
From NutFixed Require Import RFPortJointPCLineage RFPortJointPCFields RFPortJointPCEX RFPortJointPCControls
 RFPortJointPCIssue CSRPortLoggedIssue CSRPortDecoderPaths CSRPortQueueRead.
From NutFixed Require Import RFPortJointPCOrigin RFPortJointPC RFPortJointBus EventPortCommit WBUPCContract CommitPCContract PCPortQueue.
From NutFixed Require Import RFPortJointPCStream.
Module RFJointPCAtCommit.
Import RFJointPCStream.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
(* Only older retirements require a target proof; no next-PC promise
   about the current issue is needed for a link computation. *)
Definition ordered w x past issue :=
 exists f pkt n src, captured past issue f pkt n src /\
 series (w::x::past) (Some (addr src)).
Theorem actual choices initial xs states u w x past issue :
 logged choices initial xs states (u::w::x::past) ->
 is_zero (Store.acc 11610%num u)=false -> ordered w x past issue ->
 Store.acc 76112%num x=C.fit (Fuint 39) (Store.acc 8977%num issue) /\
 Store.acc 19147%num u=pc (C.fit (Fuint 39) (Store.acc 8977%num issue)) /\
 C.fit (Fuint 64) (Store.acc 8988%num u)=C.fit (Fuint 64) (Store.acc 11601%num u).
Proof.
 move=> Log Active [f [pkt [n [src [[[Sel [Push [Pos Info]]] Decode] Earlier]]]]].
 have [p [prev [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [p1 [prev1 [i1 [wv [AtX [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [p2 [prev2 [i2 [xv [Older [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ AtX.
 have Ready:=RFJointPCStream.advance _ _ Earlier.
 cbn [option_map] in Ready.
 have Ref:=RFJointPC.reference _ _ _ _ _ _ _ Log Ready.
 have Fields:=RFJointPCFields.fields _ _ _ _ _ _ _ Sel Push Pos _ _ Older.
 rewrite Decode in Fields.
 have Fit:C.fit (Fuint 39) (Store.acc 8977%num issue)=Store.acc 8977%num issue.
 { by rewrite Fields /addr RFJointPC.T.fit_idempotent. }
 subst u w x.
 have [Pulse _]:=EventPortCommit.EventPortCommit.commit_capture xv wv uv Active.
 have Track:=RFJointPCEX.history _ _ _ _ Sel _ _ _ _ _ xv Older.
 have WB:=WBUPCContract.WBUPCContract.wbu_pc_two_views _ _ _ _ _ _ _ _ xv wv Pulse.
 have EX:=path_value (RFStorage.snapshot xv) _ _ _ _ RFJointPC.ex_path.
 have Exec:=path_value (RFStorage.snapshot xv) _ _ _ _ PCPortQueue.PCPortQueue.execute.
 have Back:=path_value (RFStorage.snapshot wv) _ _ _ _ PCPortQueue.PCPortQueue.wb.
 have Commit:=CommitPCContract.CommitPCContract.commit_pc_two_views _ _ _ _ _ _ _ _ wv uv.
 have Arch:=path_value (RFStorage.snapshot uv) _ _ _ _ RFJointPC.ref_path.
 unfold lane_store in WB,Track,Commit,Ref.
 rewrite Track RFJointPC.T.fit_idempotent in EX Exec.
 rewrite Exec RFJointPC.T.fit_idempotent in WB.
 rewrite WB RFJointPC.T.fit_idempotent Fit in Back.
 rewrite Back in Commit. rewrite fit_pc -Fields in Ref.
 split;first exact EX. split;first by rewrite Fit;exact Ref.
 unfold lane_store. rewrite Commit -Arch Ref. exact (fit_pc _).
Qed.
Print Assumptions actual.
End RFJointPCAtCommit.
