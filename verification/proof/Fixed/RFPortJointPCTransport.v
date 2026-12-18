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
Module RFJointPCTransport.
Import RFJointPCOrigin.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Definition narrow s:=C.fit (Fuint 39) (Store.acc 86767%num s).
Definition value s:=CommitPCContract.CommitPCContract.pc_sign_extension39 (narrow s).
Theorem transport choices init initial xs states u w x past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial ->
 logged choices initial xs states (u::w::x::past) ->
 is_zero (Store.acc 11610%num u)=false -> Store.acc 8408%num x<>zeros 64 ->
 exists issue f pkt n source,
 packet past issue f pkt n source /\
 Store.acc 8988%num u=value source /\
 Store.acc 76112%num x=narrow source /\
 Store.acc 76035%num x=C.fit (Fuint 64) (Store.acc 82681%num source) /\
 (Store.acc 8503%num issue=[::true] -> Store.acc 76117%num x=low 64 (value source)).
Proof.
 move=> Init Log Active NZ.
 have [p [prev [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [p1 [prev1 [i1 [wv [AtX [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [p2 [prev2 [i2 [xv [Older [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ AtX.
 have [issue [f [pkt [n [src [Owner [PC [Inst [Head Controls]]]]]]]]]:=
   actual _ _ _ _ _ _ _ Init AtX NZ.
 subst u w x.
 have [Pulse _]:=EventPortCommit.EventPortCommit.commit_capture xv wv uv Active.
 have WB:=WBUPCContract.WBUPCContract.wbu_pc_two_views _ _ _ _ _ _ _ _ xv wv Pulse.
 have EX:=path_value (RFStorage.snapshot xv) _ _ _ _ RFJointPC.ex_path.
 have Exec:=path_value (RFStorage.snapshot xv) _ _ _ _ PCPortQueue.PCPortQueue.execute.
 have Back:=path_value (RFStorage.snapshot wv) _ _ _ _ PCPortQueue.PCPortQueue.wb.
 have Commit:=CommitPCContract.CommitPCContract.commit_pc_two_views _ _ _ _ _ _ _ _ wv uv.
 unfold lane_store in WB,PC,Commit.
 rewrite PC RFJointPC.T.fit_idempotent in EX Exec.
 rewrite Exec RFJointPC.T.fit_idempotent in WB.
 rewrite WB RFJointPC.T.fit_idempotent in Back.
 rewrite Back in Commit.
 exists issue,f,pkt,n,src. split;first exact Owner.
 split;first exact Commit. split;first exact EX. split;first exact Inst.
 move=> Kind. have Sel:=proj1 Owner.
 have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices initial _ _
    (RFJointPCControls.member _ _ Sel) _ _ Older.
 subst issue. have Alias:=path_value snap _ _ _ _ PCPortQueue.PCPortQueue.front.
 have Issue:=RFJointPCIssue.source snap (Controls Kind).
 have Front:=path_value snap _ _ _ _ RFJointPCIssue.path.
 rewrite Front -Alias Head in Issue.
 have Left:=RFCSRIssue.history choices initial _ _ Sel _ _ _ _ _ xv Older RFCSRIssue.G.Left.
 change (Store.acc 8356%num (lane_store xv)=C.fit (Fuint 64) (Store.acc 8926%num (C.current_values st))) in Left.
 have Cut:=RFJointBus.value (RFStorage.snapshot xv) false false.
 change (Store.acc 76117%num (lane_store xv)=low 64 (Store.acc 8356%num (lane_store xv))) in Cut.
 by rewrite Cut Left Issue RFJointPC.T.fit_uint_low (low_low _ (leqnn 64)).
Qed.
Print Assumptions transport.
End RFJointPCTransport.
