From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutUpdated Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutUpdated Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutUpdated Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutUpdated Require Import RFPortShiftRef RFPortDivider RFPortDivUnsigned. From NutProof Require Import MUL64Arithmetic Word32SignExtensionFacts.
From NutUpdated Require Import RFPortLoadBindings RFPortLoadRoute RFPortLoadReference RFPortLoadSelect RFPortLoadOffset RFPortLoadPartial RFPortLoadReferenceShift.
From NutUpdated Require Import RFPortForwardOperands RFPortForwardBank RFPortForwardRead
 RFPortForwardLedger RFPortForwardEX.
Module RFForwardSchedule.
Import RFForwardOperands RFForwardLedger.
(* Newest cycle first. In the EX case the first sample after issue
   must be the selected producer's surviving writeback. Later writes to
   unrelated registers do not interfere, including on arbitrary stalls. *)
Definition dispatch right issue i newer :=
 if ex right issue then
   exists after hold, newer=hold++[::after] /\ List.Forall (quiet i) hold /\
    RFForwardEX.survives issue after /\ wrote i after=true
 else if wb right issue then
   List.Forall (quiet i) newer /\ wrote i issue=true
 else List.Forall (quiet i) newer /\ quiet i issue.
Definition control right issue i newer :=
 if i==0 then ex right issue=false /\ wb right issue=false
 else dispatch right issue i newer.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Theorem read choices init xs states newer issue tail right :
 logged choices init xs states (newer++issue::tail) -> scanned (newer++issue::tail) ->
 let addr:=Store.acc (RFForwardBank.src right) issue in
 let i:=to_nat addr in control right issue i newer ->
 forwarded right issue=if i==0 then zeros 64 else source (latest i (newer++issue::tail)).
Proof.
 move=> Log Scan addr i. unfold control,forwarded,RFForwardRead.bank_value.
 fold addr. fold i. case Zero:(i==0).
 - by move=> [Ex Wb];rewrite Ex Wb.
 - move=> Grant. have B:=earlier _ _ _ Scan.
   have [p [prev Suffix]]:=RFProduct.suffix _ _ _ _ _ Log newer (issue::tail) Logic.eq_refl.
   have [py [old [iy [v [_ [_ [st [te [Snap Eq]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Suffix.
   have Bound:i<32.
   { have W:=RFForwardBank.index_width Snap right. rewrite Eq in W. change (size addr=5) in W.
     have R:=to_nat_bounded addr. rewrite W in R. exact R. }
   have Pos:0<i by rewrite lt0n Zero.
   unfold dispatch in Grant. case Ex:(ex right issue) in Grant *.
   + have [after [later [Split [NoWrites [Edge Write]]]]]:=Grant.
     subst newer. rewrite -catA in Log |- *.
     have [q [prev2 Adj]]:=RFProduct.suffix _ _ _ _ _ Log later (after::issue::tail) Logic.eq_refl.
     have Value:=RFForwardEX.next _ _ _ _ _ _ _ Adj Edge.
     rewrite (hold _ _ _ NoWrites).
     change (low 64 (Store.acc 8417%num issue)=source (latest i (after::issue::tail))).
     by rewrite local_write Write Value.
   + case Wb:(wb right issue) in Grant *.
     * have [NoWrites Write]:=Grant. by rewrite (hold _ _ _ NoWrites) local_write Write.
     * have [NoWrites [Live Skip]]:=Grant.
       rewrite (hold _ _ _ NoWrites) local_write Skip /prior Live.
       exact (RFForwardLedger.read i issue tail Pos Bound B).
Qed.
Print Assumptions read.
End RFForwardSchedule.
