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
From NutUpdated Require Import CSRPortLog.
Module RFForwardLedger.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Definition bank_before s past :=
 forall p, List.In p DUTRFSharedMetadata.lanes ->
 Store.acc (rf_register p) s = source (latest (rf_index p) past).
Fixpoint scanned (stores:seq Store.t) : Prop :=
 match stores with
 | [::] => True
 | s::past => bank_before s past /\ scanned past
 end.
Lemma certified choices initial xs states st :
 RFTrace.history choices initial xs states st ->
 exists stores, logged choices initial xs states stores /\ scanned stores /\
 forall p, List.In p DUTRFSharedMetadata.lanes ->
 Store.acc (rf_register p) (C.next_registers st)=source (latest (rf_index p) stores).
Proof.
 move=> Trace. induction Trace as [st Root Zero|prefix previous old sample states st Trace IH Eval Root Update].
 - exists [::]. split;first constructor. split;first exact Logic.I.
   move=> p Member. exact (proj2 (Zero p Member)).
 - have [tail [Log [Scan Prev]]]:=IH. exists (C.current_values st::tail). split.
   + exact (RFObservation.append choices initial prefix previous tail sample states st Log Eval Root).
   + split.
     * split;last exact Scan. move=> p Member. exact (Logic.eq_trans (proj1 (Update p Member)) (Prev p Member)).
     * move=> p Member. by rewrite (proj2 (Update p Member)) (Prev p Member) latest_step.
Qed.
Lemma recorded choices initial xs states st stores :
 RFTrace.history choices initial xs states st ->
 logged choices initial xs states stores -> scanned stores.
Proof.
 move=> Hist Log. have [other [Before [Scan _]]]:=certified _ _ _ _ _ Hist.
 by rewrite -(CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Before Log).
Qed.
Lemma earlier newer issue tail :
 scanned (newer++issue::tail) -> bank_before issue tail.
Proof.
 elim:newer=>[|x rest IH].
 - by move=> [H _].
 - move=> [_ H]. exact (IH H).
Qed.
Lemma read i issue tail : 0<i -> i<32 -> bank_before issue tail ->
 low 64 (Store.acc (RFTrace.bank i) issue)=source (latest i tail).
Proof.
 move=> Pos Bound Bank.
 have Member:i \in iota 1 31 by rewrite mem_iota Pos.
 rewrite -DUTRFSharedMetadata.lanes_cover_nonzero_registers in Member.
 have In:List.In i (map rf_index DUTRFSharedMetadata.lanes).
 { move:Member. generalize (map rf_index DUTRFSharedMetadata.lanes). elim=> [|a xs IH] //.
   rewrite inE. case/orP=>[/eqP ->|H];[by left|right;exact (IH H)]. }
 apply List.in_map_iff in In. have [p [Eq M]]:=In. subst i.
 by rewrite -(RFTrace.bank_id p M) (Bank p M) RFJoint.low_source.
Qed.
Definition quiet i s := is_zero (Store.acc 8544%num s)=true /\ wrote i s=false.
Lemma hold i newer older : List.Forall (quiet i) newer ->
 source (latest i (newer++older))=source (latest i older).
Proof.
 move=> H. induction H as [|s rest [Live Skip] Held IH];first reflexivity.
 change (source (latest i (s::rest++older))=source (latest i older)).
 by rewrite local_write Skip /prior Live.
Qed.
Print Assumptions recorded.
Print Assumptions read.
End RFForwardLedger.
