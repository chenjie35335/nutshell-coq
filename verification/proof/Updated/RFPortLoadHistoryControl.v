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
From NutUpdated Require Import RFPortLoadValues RFPortCSRLogic.
Module RFLoadControl.
Import ReferenceLoads CSRRead.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Lemma t76055 : check_wire S.table S.base 76055%num 7.
Proof. vm_compute. reflexivity. Qed.
Lemma t80141 : check_wire S.table S.base 80141%num 3.
Proof. vm_compute. reflexivity. Qed.
Lemma t80157 : check_wire S.table S.base 80157%num 7.
Proof. vm_compute. reflexivity. Qed.
Lemma t80162 : check_wire S.table S.base 80162%num 1.
Proof. vm_compute. reflexivity. Qed.
Lemma t76059 : check_wire S.table S.base 76059%num 1.
Proof. vm_compute. reflexivity. Qed.
Lemma p76055 : chain S.table S.base regs 7 76055%num 8366%num [::23510].
Proof. vm_compute. reflexivity. Qed.
Lemma p80157 : chain S.table S.base regs 7 80157%num 80156%num [::18549].
Proof. vm_compute. reflexivity. Qed.
Lemma p76059 : chain S.table S.base regs 1 76059%num 76058%num [::23507].
Proof. vm_compute. reflexivity. Qed.
Lemma p80162 : chain S.table S.base regs 1 80162%num 80161%num [::18546].
Proof. vm_compute. reflexivity. Qed.

Definition steps := [::lo_module_0_stmt_18356;lo_module_0_stmt_18379;lo_module_0_stmt_18394;lo_module_0_stmt_18409;lo_module_0_stmt_18426;lo_module_0_stmt_18434;lo_module_0_stmt_18442;lo_module_0_stmt_18450;lo_module_0_stmt_18459;lo_module_0_stmt_18469].
Definition inputs := [::(76055%num,Fuint 7)].
Lemma steps_ok : all (check_node dictionary) steps.
Proof. vm_compute. reflexivity. Qed.
Lemma other : check_type_targets [::80227%num] (Fuint 7) (propagate_node_types steps (frontier_type_table inputs)).
Proof. vm_compute. reflexivity. Qed.
Lemma route : hit 80156%num (gate (ref 80114%num) (ref 76055%num) (ref 80227%num)).
Proof. vm_compute. reflexivity. Qed.
Definition control := [::lo_module_0_stmt_18326;lo_module_0_stmt_18311;lo_module_0_stmt_18312;
 lo_module_0_stmt_18505;lo_module_0_stmt_17917;lo_module_0_stmt_17918;lo_module_0_stmt_17919;
 lo_module_0_stmt_17920;lo_module_0_stmt_17921].
Lemma valid : all (check_node dictionary) control.
Proof. vm_compute. reflexivity. Qed.
Definition tagbits op := from_nat 7 (tag op).
Definition narrow op := if byte_kind op is Some _ then true else false.
Definition seed op (a b:bool) := [::(80141%num,(Fuint 3,zeros 3));(76055%num,(Fuint 7,tagbits op));
 (80157%num,(Fuint 7,tagbits op));(76059%num,(Fuint 1,[::a]));(80162%num,(Fuint 1,[::b]))].
Definition idle := [::(80141%num,(Fuint 3,zeros 3))].
Lemma sense : all (check_node dictionary) [::lo_module_0_stmt_18326].
Proof. vm_compute. reflexivity. Qed.
Lemma ready : V.check_value_target 80114%num [::true] (V.run_value_flow idle [::lo_module_0_stmt_18326]).
Proof. vm_compute. reflexivity. Qed.
Lemma checked op a b : let t:=V.run_value_flow (seed op a b) control in
 V.check_value_target 80199%num [::false] t && (V.check_value_target 80201%num [::false] t &&
 V.check_value_target 80507%num [::narrow op] t).
Proof. destruct op;case:a;case:b;vm_compute;reflexivity. Qed.
Lemma bit1 v : size (v:bits) = 1 -> exists b:bool,v=[::b].
Proof. case:v=>[|x [|y ys]] //; by exists x. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs steps control.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma alternate : TE.vtyp 80227%num te=Fuint 7.
Proof.
 apply (checked_type_targets_sound inputs steps [::80227%num] (Fuint 7) te).
 - constructor;first exact (wire snap _ _ t76055). constructor.
 - apply (formal_node_equations_give_type_equations choices phase [::] te s steps).
   exact (equations snap _ steps_ok).
 - exact other.
 - by left.
Qed.
Lemma function op : Store.acc 80141%num s=zeros 3 -> Store.acc 76055%num s=tagbits op ->
 Store.acc 80157%num s=tagbits op.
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
Lemma gates op : Store.acc 80141%num s=zeros 3 -> Store.acc 76055%num s=tagbits op ->
 Store.acc 80157%num s=tagbits op -> RFLoadValues.controls op s.
Proof.
 move=> Idle Code Fun.
 have [a A]:=bit1 (Store.acc 76059%num s) ltac:(by rewrite (path_value snap _ _ _ _ p76059) T.fit_uint_low size_low).
 have [b B]:=bit1 (Store.acc 80162%num s) ltac:(by rewrite (path_value snap _ _ _ _ p80162) T.fit_uint_low size_low).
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
Theorem actual op : Store.acc 80141%num s=zeros 3 -> Store.acc 8366%num s=tagbits op ->
 Store.acc 80157%num s=tagbits op /\ RFLoadValues.controls op s.
Proof.
 move=> Idle Code.
 have Ex:Store.acc 76055%num s=tagbits op by rewrite (path_value snap _ _ _ _ p76055) Code; destruct op.
 have Fun:=function op Idle Ex. exact (conj Fun (gates op Idle Ex Fun)).
Qed.
End Runtime.
Print Assumptions actual.
End RFLoadControl.
