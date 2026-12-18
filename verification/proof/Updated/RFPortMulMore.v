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
From NutUpdated Require Import RFPortDivUnsignedWord RFPortMulOperands.
From NutProof Require MULW64Arithmetic MULHighArithmetic.
From NutUpdated Require Import RFPortMulMoreBindings.
Module RFMulMore.
Module H:=DUTMULHighResultFacts.
Module MA:=MULHighModeArithmetic.
Module M:=MUL64Arithmetic.MUL64Arithmetic.
Module W:=Word32SignExtensionFacts.Word32SignExtensionFacts.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Inductive kind:=MULH|MULHSU|MULW.
Definition output k:=match k with MULH=>51932%num|MULHSU=>51809%num|MULW=>51061%num end.
Definition tag k:=match k with MULH=>1|MULHSU=>2|MULW=>8 end.
Definition calculate k:=match k with
 | MULH=>ReferenceMULHActualArithmetic.calculate
 | MULHSU=>ReferenceMULHSUActualArithmetic.calculate
 | MULW=>ReferenceMULWActualArithmetic.calculate end.
Lemma reference {choices phase previous inputs states} (v:edge_view choices phase previous inputs states) k:
 Store.acc (output k) (lane_store v)=calculate k (Store.acc 30773%num (lane_store v)) (Store.acc 50550%num (lane_store v)).
Proof.
 destruct k;[exact (ReferenceMULHActualArithmetic.actual_value v)|
 exact (ReferenceMULHSUActualArithmetic.actual_value v)|exact (ReferenceMULWActualArithmetic.actual_value v)].
Qed.
Lemma word_low a b:low 64 a=b -> W.calculate a=W.calculate b.
Proof. move=> <-. by rewrite /W.calculate (low_low _ (Logic.eq_refl true:32<=64)). Qed.
Section Views.
Context choices p0 p1 p2 p3 p4 older i0 s0 i1 s1 i2 s2 i3 s3 i4 s4
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:ActualFlatEdgeView.edge_view choices p2 s1 i2 s2)
 (v3:ActualFlatEdgeView.edge_view choices p3 s2 i3 s3)
 (v4:ActualFlatEdgeView.edge_view choices p4 s3 i4 s4).
Local Notation x := (Store.acc 76035%num (lane_store v0)).
Local Notation y := (Store.acc 76034%num (lane_store v0)).
Theorem upper op :
 Store.acc 76033%num (lane_store v0) = from_nat 7 (H.tag op) ->
 Store.acc 76033%num (lane_store v4) = from_nat 7 (H.tag op) ->
 Store.acc 76379%num (lane_store v4) = MA.calculate op x y.
Proof.
 move=> Start Finish.
 have [Left Right] := DUTMULHighInputLookup.actual_inputs v0 op Start.
 have X:=DUTMULHighInputLookup.source_width v0 false.
 have Y:=DUTMULHighInputLookup.source_width v0 true.
 change (size x=64) in X. change (size y=64) in Y.
 have L:Store.acc 79603%num (lane_store v0)=MA.left op x by destruct op.
 have R:Store.acc 79601%num (lane_store v0)=MA.right op y by destruct op.
 have LS:size (MA.left op x)=65 by destruct op;rewrite /MA.left ?size_sext ?size_zext X.
 have RS:size (MA.right op y)=65 by destruct op;rewrite /MA.right ?size_sext ?size_zext Y.
 rewrite (DUTMULFullPipelineArithmetic.four_edge_high_result choices p0 p1 p2 p3 p4
   older i0 s0 i1 s1 i2 s2 i3 s3 i4 s4 v0 v1 v2 v3 v4 op Finish).
 by rewrite L R (RFProduct.signed_width _ LS) (RFProduct.signed_width _ RS) (MA.encoded_high op x y X Y).
Qed.
Theorem word :
 Store.acc 76033%num (lane_store v0) = from_nat 7 8 ->
 Store.acc 76033%num (lane_store v4) = from_nat 7 8 ->
 Store.acc 76379%num (lane_store v4) = MULW64Arithmetic.MULW64Arithmetic.calculate x y.
Proof.
 move=> Start Finish.
 have [L0 R0] := DUTMULWInputLookup.actual_inputs v0 Start.
 rewrite (DUTMULWResult.actual_result v4 Finish). apply word_low.
 have [_ [Left [Right Pipe]]] := MDUMultiplierPipelineAlignment.four_edge_alignment
   choices p0 p1 p2 p3 p4 older i0 s0 i1 s1 i2 s2 i3 s3 i4 s4 v0 v1 v2 v3 v4.
 have Width := DUTMULProductInputs.actual_product_width v1.
 rewrite !(@M.signed_fit_exact _ _ Width) in Pipe.
 have [CL CR] := DUTMULProductInputs.actual_casts v1.
 rewrite (DUTMULResult.actual_mul_output v4) Pipe (DUTMULProduct.actual_product v1) /M.calculate CL CR Left Right.
 rewrite !(P.fit_uint_low 65) !(M.signed_fit_exact _ _ (size_low _ _)).
 by rewrite !(@low_low _ 64 65 Logic.eq_refl) L0 R0.
Qed.
Theorem product k :
 Store.acc 76033%num (lane_store v0)=from_nat 7 (tag k) ->
 Store.acc 76033%num (lane_store v4)=from_nat 7 (tag k) ->
 Store.acc 76379%num (lane_store v4)=calculate k x y.
Proof. destruct k;[exact (upper H.SignedSigned)|exact (upper H.SignedUnsigned)|exact word]. Qed.
End Views.
(* The issue and the result use four consecutive physical edges. *)
Definition conditions k s (_:Store.t) past :=
 exists s3 s2 s1 s0 rest,past=s3::s2::s1::s0::rest /\
 Store.acc 76033%num s0=from_nat 7 (tag k) /\
 Store.acc 30773%num s=Store.acc 76035%num s0 /\ Store.acc 50550%num s=Store.acc 76034%num s0.
Definition accepts:=RFMDU.accepts output tag conditions.
Theorem checked:RFJoint.proved accepts.
Proof.
 apply (RFMDU.checked output tag conditions).
 move=> choices initial xs states older p0 old0 i0 p1 old1 i1 states1 d r k Log Op
   [s3 [s2 [s1 [s0 [rest [Eq [Start [L R]]]]]]]].
 subst older.
 have [p4 [st3 [i4 [v4 [L3 [E4 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [p3 [st2 [i3 [v3 [L2 _]]]]]:=RFProduct.peel _ _ _ _ _ _ L3.
 have [p2 [st1 [i2 [v2 [L1 _]]]]]:=RFProduct.peel _ _ _ _ _ _ L2.
 have [pt [st0 [it [v1 [L0 _]]]]]:=RFProduct.peel _ _ _ _ _ _ L1.
 have [p [prev [i [v0 [_ [E0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ L0.
 rewrite (reference r k) L R E0 E4. rewrite E4 in Op. rewrite E0 in Start.
 symmetry. exact (product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v0 v1 v2 v3 v4 k Start Op).
Qed.
Print Assumptions checked.
End RFMulMore.
