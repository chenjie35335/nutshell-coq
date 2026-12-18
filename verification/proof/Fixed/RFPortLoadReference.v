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
From NutFixed Require Import RFPortLoadBindings RFPortLoadSelect RFPortLoadReferenceShift RFPortLoadReferenceMasks RFPortLoadDouble RFPortLoadCompressedWord RFPortLoadCompressedDouble.
Module ReferenceLoads.
Inductive operation := LB | LH | LW | LBU | LHU | LWU | LD | CLW | CLWSP | CLD | CLDSP.
Definition output op := match op with
|LB=>64656%num
|LH=>64269%num
|LW=>63866%num
|LBU=>63466%num
|LHU=>63066%num
|LWU=>59654%num
|LD=>59253%num
|CLW=>57485%num
|CLWSP=>56794%num
|CLD=>53731%num
|CLDSP=>53057%num end.
Definition address op := match op with
|LB=>64675%num
|LH=>64288%num
|LW=>63885%num
|LBU=>63482%num
|LHU=>63082%num
|LWU=>59670%num
|LD=>59270%num
|CLW=>57504%num
|CLWSP=>56832%num
|CLD=>53748%num
|CLDSP=>53075%num end.
Definition row_index op := match op with
|LB=>77
|LH=>76
|LW=>75
|LBU=>74
|LHU=>73
|LWU=>53
|LD=>52
|CLW=>42
|CLWSP=>41
|CLD=>23
|CLDSP=>22 end.
Definition tag op := match op with
|LB=>0
|LH=>1
|LW=>2
|LBU=>4
|LHU=>5
|LWU=>6
|LD=>3
|CLW=>2
|CLWSP=>2
|CLD=>3
|CLDSP=>3 end.
Definition byte_kind op := match op with
|LB=>Some DUTLoadFormatGuards.SignedByte
|LH=>Some DUTLoadFormatGuards.SignedHalf
|LW=>Some DUTLoadFormatGuards.SignedWord
|LBU=>Some DUTLoadFormatGuards.UnsignedByte
|LHU=>Some DUTLoadFormatGuards.UnsignedHalf
|LWU=>Some DUTLoadFormatGuards.UnsignedWord
|LD=>None
|CLW=>Some DUTLoadFormatGuards.SignedWord
|CLWSP=>Some DUTLoadFormatGuards.SignedWord
|CLD=>None
|CLDSP=>None end.
Definition calculate op word := match byte_kind op with Some kind=>DUTLoadNarrowFormatSelect.calculate kind word|None=>word end.
Lemma row_source op :
 ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.row_data
 (nth (ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.WriteRow [::] None 0 0%num) ReferenceLayout.writes (row_index op)) = output op.
Proof. destruct op;vm_compute;reflexivity. Qed.
Theorem actual_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 Store.acc(output op)(ActualRegisterLane.lane_store view)=
 calculate op (RefLoadShiftMath.read_shift (Store.acc(address op)(ActualRegisterLane.lane_store view)) (Store.acc 53066%num(ActualRegisterLane.lane_store view))).
Proof.
 destruct op.
 - exact(RefLoadMasks.actual_response_leaf view DUTLoadFormatGuards.SignedByte).
 - exact(RefLoadMasks.actual_response_leaf view DUTLoadFormatGuards.SignedHalf).
 - exact(RefLoadMasks.actual_response_leaf view DUTLoadFormatGuards.SignedWord).
 - exact(RefLoadMasks.actual_response_leaf view DUTLoadFormatGuards.UnsignedByte).
 - exact(RefLoadMasks.actual_response_leaf view DUTLoadFormatGuards.UnsignedHalf).
 - exact(RefLoadMasks.actual_response_leaf view DUTLoadFormatGuards.UnsignedWord).
 - exact(RefLoadDouble.actual_leaf view).
 - exact(ReferenceCLWLoadDataShape.actual_leaf view).
 - exact(ReferenceCLWSPLoadDataShape.actual_leaf view).
 - exact(ReferenceCLDLoadDataShape.actual_leaf view).
 - exact(ReferenceCLDSPLoadDataShape.actual_leaf view).
Qed.
Print Assumptions row_source.
Print Assumptions actual_value.
End ReferenceLoads.
