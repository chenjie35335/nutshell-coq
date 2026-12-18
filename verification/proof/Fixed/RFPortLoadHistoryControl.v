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
From NutFixed Require Import RFPortLoadValues ForwardNodes.
Module RFLoadControl.
Import ReferenceLoads CSRRead.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Lemma t76055 : check_wire S.table S.base 76067%num 7.
Proof. vm_compute. reflexivity. Qed.
Lemma t80141 : check_wire S.table S.base 80153%num 3.
Proof. vm_compute. reflexivity. Qed.
Lemma t80157 : check_wire S.table S.base 80169%num 7.
Proof. vm_compute. reflexivity. Qed.
Lemma t80162 : check_wire S.table S.base 80174%num 1.
Proof. vm_compute. reflexivity. Qed.
Lemma t76059 : check_wire S.table S.base 76071%num 1.
Proof. vm_compute. reflexivity. Qed.
Lemma p76055 : chain S.table S.base regs 7 76067%num 8366%num [::23516].
Proof. vm_compute. reflexivity. Qed.
Lemma p80157 : chain S.table S.base regs 7 80169%num 80168%num [::18555].
Proof. vm_compute. reflexivity. Qed.
Lemma p76059 : chain S.table S.base regs 1 76071%num 76070%num [::23513].
Proof. vm_compute. reflexivity. Qed.
Lemma p80162 : chain S.table S.base regs 1 80174%num 80173%num [::18552].
Proof. vm_compute. reflexivity. Qed.

Definition steps := [::lo_module_0_stmt_18362;lo_module_0_stmt_18385;lo_module_0_stmt_18400;lo_module_0_stmt_18415;lo_module_0_stmt_18432;lo_module_0_stmt_18440;lo_module_0_stmt_18448;lo_module_0_stmt_18456;lo_module_0_stmt_18465;lo_module_0_stmt_18475].
Definition inputs := [::(76067%num,Fuint 7)].
Lemma steps_ok : all (check_node dictionary) steps.
Proof. vm_compute. reflexivity. Qed.
Lemma other : check_type_targets [::80239%num] (Fuint 7) (propagate_node_types steps (frontier_type_table inputs)).
Proof. vm_compute. reflexivity. Qed.
Lemma route : hit 80168%num (gate (ref 80126%num) (ref 76067%num) (ref 80239%num)).
Proof. vm_compute. reflexivity. Qed.
Definition control := [::lo_module_0_stmt_18332;lo_module_0_stmt_18317;lo_module_0_stmt_18318;
 lo_module_0_stmt_18511;lo_module_0_stmt_17923;lo_module_0_stmt_17924;lo_module_0_stmt_17925;
 lo_module_0_stmt_17926;lo_module_0_stmt_17927].
Lemma valid : all (check_node dictionary) control.
Proof. vm_compute. reflexivity. Qed.
Definition tagbits op := from_nat 7 (tag op).
Definition narrow op := if byte_kind op is Some _ then true else false.
Definition seed op (a b:bool) := [::(80153%num,(Fuint 3,zeros 3));(76067%num,(Fuint 7,tagbits op));
 (80169%num,(Fuint 7,tagbits op));(76071%num,(Fuint 1,[::a]));(80174%num,(Fuint 1,[::b]))].
Definition idle := [::(80153%num,(Fuint 3,zeros 3))].
Lemma sense : all (check_node dictionary) [::lo_module_0_stmt_18332].
Proof. vm_compute. reflexivity. Qed.
Lemma ready : V.check_value_target 80126%num [::true] (V.run_value_flow idle [::lo_module_0_stmt_18332]).
Proof. vm_compute. reflexivity. Qed.
Lemma checked op a b : let t:=V.run_value_flow (seed op a b) control in
 V.check_value_target 80211%num [::false] t && (V.check_value_target 80213%num [::false] t &&
 V.check_value_target 80519%num [::narrow op] t).
Proof. destruct op;case:a;case:b;vm_compute;reflexivity. Qed.
Lemma bit1 v : size (v:bits) = 1 -> exists b:bool,v=[::b].
Proof. case:v=>[|x [|y ys]] //; by exists x. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs steps control.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma alternate : TE.vtyp 80239%num te=Fuint 7.
Proof.
 apply (checked_type_targets_sound inputs steps [::80239%num] (Fuint 7) te).
 - constructor;first exact (wire snap _ _ t76055). constructor.
 - apply (formal_node_equations_give_type_equations choices phase [::] te s steps).
   exact (equations snap _ steps_ok).
 - exact other.
 - by left.
Qed.
Lemma function op : Store.acc 80153%num s=zeros 3 -> Store.acc 76067%num s=tagbits op ->
 Store.acc 80169%num s=tagbits op.
Proof.
 move=> Idle Code.
 have Facts:V.frontier_facts te s idle.
 { constructor;first exact (conj (wire snap _ _ t80141) Idle). constructor. }
 have Sel:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ sense) ready.
 have [_ E]:=read snap _ _ route Logic.eq_refl.
 rewrite /gate T.value_mux !T.value_ref Sel Code in E.
 cbn [ref LoFirrtl.type_of_fexpr] in E. rewrite (wire snap _ _ t76055) alternate in E.
 rewrite (path_value snap _ _ _ _ p80157) E. by destruct op.
Qed.
Lemma gates op : Store.acc 80153%num s=zeros 3 -> Store.acc 76067%num s=tagbits op ->
 Store.acc 80169%num s=tagbits op -> RFLoadValues.controls op s.
Proof.
 move=> Idle Code Fun.
 have [a A]:=bit1 (Store.acc 76071%num s) ltac:(by rewrite (path_value snap _ _ _ _ p76059) T.fit_uint_low size_low).
 have [b B]:=bit1 (Store.acc 80174%num s) ltac:(by rewrite (path_value snap _ _ _ _ p80162) T.fit_uint_low size_low).
 have Facts:V.frontier_facts te s (seed op a b).
 { constructor;first exact (conj (wire snap _ _ t80141) Idle).
   constructor;first exact (conj (wire snap _ _ t76055) Code).
   constructor;first exact (conj (wire snap _ _ t80157) Fun).
   constructor;first exact (conj (wire snap _ _ t76059) A).
   constructor;first exact (conj (wire snap _ _ t80162) B). constructor. }
 have /andP [SC /andP [AMO Part]] := checked op a b.
 have Eq:=equations snap _ valid.
 unfold RFLoadValues.controls.
 rewrite (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq SC)
   (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq AMO)
   (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq Part).
 destruct op; repeat split; reflexivity.
Qed.
Theorem actual op : Store.acc 80153%num s=zeros 3 -> Store.acc 8366%num s=tagbits op ->
 Store.acc 80169%num s=tagbits op /\ RFLoadValues.controls op s.
Proof.
 move=> Idle Code.
 have Ex:Store.acc 76067%num s=tagbits op by rewrite (path_value snap _ _ _ _ p76055) Code; destruct op.
 have Fun:=function op Idle Ex. exact (conj Fun (gates op Idle Ex Fun)).
Qed.
End Runtime.
Print Assumptions actual.
End RFLoadControl.
