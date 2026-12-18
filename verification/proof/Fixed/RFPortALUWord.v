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
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutFixed Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutFixed Require Import RFPortShiftRef RFPortDivider RFPortDivUnsigned. From NutProof Require Import MUL64Arithmetic Word32SignExtensionFacts.
From NutFixed Require Import RFPortShiftDUT RFPortDivUnsignedWord RFPortAdd RFPortSub RFPortCompare RFPortPaired.
From NutProof Require SLLWArithmeticFacts SRLWArithmeticFacts SRAWArithmeticFacts.
Import RFSub.
From NutFixed Require Import RFPortWordReference RFPortWordDUT.
Module RFALUWord.
Module D:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module W:=Word32SignExtensionFacts.Word32SignExtensionFacts.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
(* The updated ADDIW expression takes the low word of the immediate
   before adding. Truncating the sum makes this projection redundant. *)
Lemma add_immediate x y :
 ReferenceADDIWActualArithmetic.calculate x (low 32 y)=ReferenceADDIWActualArithmetic.calculate x y.
Proof.
 rewrite /ReferenceADDIWActualArithmetic.calculate /W.calculate
    -(ReferenceADDWActualArithmetic.low32_add x (low 32 y))
    (low_low _ (leqnn 32)) ReferenceADDWActualArithmetic.low32_add.
 reflexivity.
Qed.
Lemma actual_addiw {choices phase previous inputs states} (v:edge_view choices phase previous inputs states) :
 Store.acc 58802%num (lane_store v)=ReferenceADDIWActualArithmetic.calculate
    (Store.acc 30773%num (lane_store v)) (Store.acc 52564%num (lane_store v)).
Proof.
 have [_ Val]:=D.node_legacy choices phase [::] _ _ _ _
  (WordReferenceNodes.equation v 0 58809%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change (Store.acc 58809%num (lane_store v)=C.fit (Fuint 32) (extract 31 0 (Store.acc 52564%num (lane_store v)))) in Val.
 rewrite (ReferenceADDIWActualArithmetic.actual_value v) Val D.fit_uint_low -(@low_as_extract 32 _ Logic.eq_refl)
  (low_low _ (leqnn 32)). exact (add_immediate _ _).
Qed.
Inductive kind:=ADDW|SUBW|ADDIW|CADDW|CSUBW|CADDIW|SLLW|SRLW|SRAW|SLLIW|SRLIW|SRAIW.
Definition output k:VarOrder.T:=match k with
 | ADDW=>58323%num
 | SUBW=>58198%num
 | ADDIW=>58802%num
 | CADDW=>52368%num
 | CSUBW=>52174%num
 | CADDIW=>52557%num
 | SLLW=>58074%num
 | SRLW=>57950%num
 | SRAW=>57825%num
 | SLLIW=>58683%num
 | SRLIW=>58564%num
 | SRAIW=>58444%num
 end.
Definition left k:VarOrder.T:=match k with
 | ADDW=>30773%num
 | SUBW=>30773%num
 | ADDIW=>30773%num
 | CADDW=>52410%num
 | CSUBW=>52217%num
 | CADDIW=>52566%num
 | SLLW=>30773%num
 | SRLW=>30773%num
 | SRAW=>30773%num
 | SLLIW=>30773%num
 | SRLIW=>30773%num
 | SRAIW=>30773%num
 end.
Definition right k:VarOrder.T:=match k with
 | ADDW=>50550%num
 | SUBW=>50550%num
 | ADDIW=>52564%num
 | CADDW=>52377%num
 | CSUBW=>52183%num
 | CADDIW=>52564%num
 | SLLW=>50550%num
 | SRLW=>50550%num
 | SRAW=>50550%num
 | SLLIW=>52564%num
 | SRLIW=>52564%num
 | SRAIW=>52564%num
 end.
Definition tag k:nat:=match k with
 | ADDW=>96
 | SUBW=>40
 | ADDIW=>96
 | CADDW=>96
 | CSUBW=>40
 | CADDIW=>96
 | SLLW=>33
 | SRLW=>37
 | SRAW=>45
 | SLLIW=>33
 | SRLIW=>37
 | SRAIW=>45
 end.
Definition operands k (s d:Store.t) :=
 Store.acc (left k) s = Store.acc 76117%num d /\ Store.acc (right k) s = Store.acc 76116%num d.
Definition accepts:=RFPaired.accepts output tag operands.
Theorem checked:RFJoint.proved accepts.
Proof.
 apply (RFPaired.checked output tag operands).
 move=> choices p0 old0 inp0 s0 p1 old1 inp1 s1 d r k Code [X Y].
 have Width:size (Store.acc 76116%num (lane_store d))=64.
 { by rewrite (ActualWordOperands.dut_operand_41618_from_register _ _ _ _ _ d) D.fit_uint_low size_low. }
 destruct k; cbn [output left right tag] in X,Y,Code |- *.
 - rewrite (ReferenceADDWActualArithmetic.actual_value r) (DUTADDWOutput.selected_output d Code) X Y. reflexivity.
 - rewrite (ReferenceSUBWActualArithmetic.actual_value r) (DUTSUBWOutput.selected_output d Code) X Y (SUBWArithmeticFacts.dut_result _ _ Width). reflexivity.
 - rewrite (actual_addiw r) (DUTADDWOutput.selected_output d Code) X Y. reflexivity.
 - rewrite (ReferenceCADDWActualArithmetic.actual_value r) (DUTADDWOutput.selected_output d Code) X Y. reflexivity.
 - rewrite (ReferenceCSUBWActualArithmetic.actual_value r) (DUTSUBWOutput.selected_output d Code) X Y (SUBWArithmeticFacts.dut_result _ _ Width). reflexivity.
 - rewrite (ReferenceCADDIWActualArithmetic.actual_value r) (DUTADDWOutput.selected_output d Code) X Y. reflexivity.
 - rewrite (ReferenceSLLWActualArithmetic.actual_value r) (DUTSLLWOutput.selected_output d Code) X Y SLLWArithmeticFacts.SLLWArithmeticFacts.word_shift. reflexivity.
 - rewrite (ReferenceSRLWActualArithmetic.actual_value r) (DUTSRLWOutput.selected_output d Code) X Y SRLWArithmeticFacts.SRLWArithmeticFacts.word_shift. reflexivity.
 - rewrite (ReferenceSRAWActualArithmetic.actual_value r) (DUTSRAWOutput.selected_output d Code) X Y SRAWArithmeticFacts.SRAWArithmeticFacts.word_shift. reflexivity.
 - rewrite (ReferenceSLLIWActualArithmetic.actual_value r) (DUTSLLWOutput.selected_output d Code) X Y SLLWArithmeticFacts.SLLWArithmeticFacts.word_shift. reflexivity.
 - rewrite (ReferenceSRLIWActualArithmetic.actual_value r) (DUTSRLWOutput.selected_output d Code) X Y SRLWArithmeticFacts.SRLWArithmeticFacts.word_shift. reflexivity.
 - rewrite (ReferenceSRAIWActualArithmetic.actual_value r) (DUTSRAWOutput.selected_output d Code) X Y SRAWArithmeticFacts.SRAWArithmeticFacts.word_shift. reflexivity.
Qed.
Print Assumptions actual_addiw.
Print Assumptions checked.
End RFALUWord.
