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
From NutFixed Require Import ForwardNodes RFPortLoadHistoryReport RFPortLoadHistoryBuffered.
Module RFLoadFire.
Import CSRRead.
Lemma ready : check_wire S.table S.base 11036%num 1.
Proof. vm_compute. reflexivity. Qed.
Lemma available : check_wire S.table S.base 10157%num 1.
Proof. vm_compute. reflexivity. Qed.
Lemma transfer : chain S.table S.base regs 1 10157%num 989%num [::92355;92669;93327;93005;94490;102488].
Proof. vm_compute. reflexivity. Qed.
Lemma n1817 : hit 1817%num (gate (ref 13%num) (num 1 [::true]) blank).
Proof. vm_compute. reflexivity. Qed.
Lemma n1799 : hit 1799%num (gate (ref 1808%num) (ref 1817%num) blank).
Proof. vm_compute. reflexivity. Qed.
Lemma n1798 : hit 1798%num (ref 1799%num).
Proof. vm_compute. reflexivity. Qed.
Lemma n989 : hit 989%num (ref 1798%num).
Proof. vm_compute. reflexivity. Qed.
Lemma n11058 : hit 11058%num (bin Band (ref 11036%num) (ref 10157%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma n11059 : hit 11059%num (gate (ref 10153%num) blank (ref 11058%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma n11057 : hit 11057%num (gate (ref 11046%num) (ref 11059%num) (ref 11058%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma n11052 : hit 11052%num (ref 11057%num).
Proof. vm_compute. reflexivity. Qed.

Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp S.base S.table dictionary regs.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma valid : Store.acc 10157%num s=
 if is_zero (Store.acc 1808%num s) then [::false] else [::~~is_zero (Store.acc 13%num s)].
Proof.
 have [t1817 v1817]:=read snap _ _ n1817 Logic.eq_refl.
 rewrite /gate T.value_mux /blank ?T.value_ref ?T.value_literal in v1817.
 cbn [gate bin ref blank num E.type_of_fexpr] in t1817,v1817.
 change (TE.vtyp 1817%num te=Fuint 1) in t1817.
 have [t1799 v1799]:=read snap _ _ n1799 Logic.eq_refl.
 rewrite /gate T.value_mux /blank ?T.value_ref ?T.value_literal in v1799.
 cbn [gate bin ref blank num E.type_of_fexpr] in t1799,v1799.
 rewrite t1817 in t1799 v1799.
 change (TE.vtyp 1799%num te=Fuint 1) in t1799.
 have [t1798 v1798]:=read snap _ _ n1798 Logic.eq_refl.
 rewrite T.value_ref in v1798.
 cbn [gate bin ref blank num E.type_of_fexpr] in t1798,v1798.
 rewrite t1799 in t1798 v1798.
 change (TE.vtyp 1798%num te=Fuint 1) in t1798.
 have [t989 v989]:=read snap _ _ n989 Logic.eq_refl.
 rewrite T.value_ref in v989.
 cbn [gate bin ref blank num E.type_of_fexpr] in t989,v989.
 rewrite t1798 in t989 v989.
 change (TE.vtyp 989%num te=Fuint 1) in t989.
 rewrite (path_value snap _ _ _ _ transfer) v989 v1798 v1799 v1817.
 by case: (is_zero (Store.acc 1808%num s));case: (is_zero (Store.acc 13%num s)).
Qed.
Lemma grant : Store.acc 10157%num s=[::false] -> Store.acc 11052%num s=[::false].
Proof.
 move=> Off.
 have t11036:=wire snap _ _ ready. have t10157:=wire snap _ _ available.
 have [t11058 v11058]:=read snap _ _ n11058 Logic.eq_refl.
 rewrite /bin LoExpressionFacts.value_binary !T.value_ref in v11058.
 cbn [gate bin ref blank num E.type_of_fexpr] in t11058,v11058.
 rewrite t11036 t10157 in t11058 v11058.
 change (TE.vtyp 11058%num te=Fuint 1) in t11058.
 have [t11059 v11059]:=read snap _ _ n11059 Logic.eq_refl.
 rewrite /gate T.value_mux /blank ?T.value_ref ?T.value_literal in v11059.
 cbn [gate bin ref blank num E.type_of_fexpr] in t11059,v11059.
 rewrite t11058 in t11059 v11059.
 change (TE.vtyp 11059%num te=Fuint 1) in t11059.
 have [t11057 v11057]:=read snap _ _ n11057 Logic.eq_refl.
 rewrite /gate T.value_mux /blank ?T.value_ref ?T.value_literal in v11057.
 cbn [gate bin ref blank num E.type_of_fexpr] in t11057,v11057.
 rewrite t11059 t11058 in t11057 v11057.
 change (TE.vtyp 11057%num te=Fuint 1) in t11057.
 have [t11052 v11052]:=read snap _ _ n11052 Logic.eq_refl.
 rewrite T.value_ref in v11052.
 cbn [gate bin ref blank num E.type_of_fexpr] in t11052,v11052.
 rewrite t11057 in t11052 v11052.
 change (TE.vtyp 11052%num te=Fuint 1) in t11052.
 rewrite Off in v11058.
 have Base:Store.acc 11058%num s=[::false].
 { rewrite v11058. cbn [E.ebinop_op]. rewrite maxnn subnn !zext0.
   rewrite T.fit_uint_low. case:(Store.acc 11036%num s)=>[|a xs]; first reflexivity.
   by rewrite andB_cons low1_cons;case:a. }
 rewrite v11052 v11057 v11059 Base.
 by case: (is_zero (Store.acc 11046%num s));case: (is_zero (Store.acc 10153%num s)).
Qed.
Theorem reported : Store.acc 11052%num s=[::true] -> RFLoadBuffered.captured s.
Proof.
 move=> Written. split;first exact Written.
 have Active:Store.acc 10157%num s<>[::false].
 { move=> Off. rewrite (grant Off) in Written. discriminate. }
 rewrite valid in Active.
 unfold RFLoadReport.reported.
 by case:(is_zero (Store.acc 1808%num s)) in Active *; case:(is_zero (Store.acc 13%num s)) in Active *.
Qed.
End Runtime.
Print Assumptions reported.
End RFLoadFire.
