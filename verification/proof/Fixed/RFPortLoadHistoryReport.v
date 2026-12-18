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
From NutFixed Require Import RFPortLoadBindings RFPortLoadRoute RFPortLoadReference RFPortLoadSelect RFPortLoadOffset RFPortLoadPartial RFPortLoadReferenceShift.
From NutFixed Require Import ForwardNodes.
Module RFLoadReport.
Import CSRRead.
Lemma wide1064 : check_wire S.table S.base 1064%num 64.
Proof. vm_compute. reflexivity. Qed.
Lemma wide10155 : check_wire S.table S.base 10155%num 64.
Proof. vm_compute. reflexivity. Qed.
Lemma wide11047 : check_wire S.table S.base 11047%num 64.
Proof. vm_compute. reflexivity. Qed.
Lemma to9048 : chain S.table S.base regs 64 9048%num 983%num [::93330;93008;94493;102491].
Proof. vm_compute. reflexivity. Qed.
Lemma to53066 : chain S.table S.base regs 64 53066%num 11031%num [::38555;91020;92076;91352].
Proof. vm_compute. reflexivity. Qed.
Lemma to10155 : chain S.table S.base regs 64 10155%num 9048%num [::92357;92672].
Proof. vm_compute. reflexivity. Qed.
Lemma h1815 : hit 1815%num (gate (ref 13%num) (ref 1064%num) blank).
Proof. vm_compute. reflexivity. Qed.
Lemma h1793 : hit 1793%num (gate (ref 1808%num) (ref 1815%num) blank).
Proof. vm_compute. reflexivity. Qed.
Lemma h1792 : hit 1792%num (ref 1793%num).
Proof. vm_compute. reflexivity. Qed.
Lemma h983 : hit 983%num (ref 1792%num).
Proof. vm_compute. reflexivity. Qed.
Lemma h11031 : hit 11031%num (gate (ref 11046%num) (ref 10155%num) (ref 11047%num)).
Proof. vm_compute. reflexivity. Qed.

Definition reported x := is_zero (Store.acc 1808%num x)=false /\ is_zero (Store.acc 13%num x)=false.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table regs C.reg_ids C.pending C.type_env.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma report : reported s -> Store.acc 9048%num s=C.fit (Fuint 64) (Store.acc 1064%num s).
Proof.
 move=> [Fire Load].
 have [A a]:=mux snap _ _ (Wire 1064%num) None h1815 (wire snap _ _ wide1064) Logic.I.
 have [B b]:=mux snap _ _ (Wire 1815%num) None h1793 A Logic.I.
 have [D d]:=ForwardAliases.alias snap _ _ h1792 B.
 have [_ f]:=ForwardAliases.alias snap _ _ h983 D.
 rewrite (path_value snap _ _ _ _ to9048) f d b . cbn [field_val]. rewrite a. cbn [field_val]. rewrite /enabled Load Fire.
 by rewrite !T.fit_uint_low !ForwardAliases.trim.
Qed.
Lemma reference : Store.acc 53066%num s=
 if is_zero (Store.acc 11046%num s) then C.fit (Fuint 64) (Store.acc 11047%num s)
 else C.fit (Fuint 64) (Store.acc 9048%num s).
Proof.
 have [_ A]:=mux snap _ _ (Wire 10155%num) (Some 11047%num) h11031
   (wire snap _ _ wide10155) (wire snap _ _ wide11047).
 rewrite (path_value snap _ _ _ _ to53066) A /enabled /field_val /arm_val
   (path_value snap _ _ _ _ to10155) !T.fit_uint_low.
 by case: (is_zero _); rewrite !ForwardAliases.trim.
Qed.
End Actual.
Print Assumptions report.
Print Assumptions reference.
End RFLoadReport.
