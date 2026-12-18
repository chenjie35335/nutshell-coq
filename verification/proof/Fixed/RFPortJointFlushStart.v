From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutFixed Require Import CheckerRows CheckerWiring ForwardNodes DUTAdd64Cone.
From NutProof Require Import ValueFlowCertificates LoExpressionFacts.
From NutFixed Require Import RFPortJointNoAGates.
From NutFixed Require Import RFPortJointLaunchTypes RFPortJointClockPins.
From NutFixed Require Import RFPortJointLaunch RFPortJointFlushLine.
Module RFJointFlushStart.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointLaunch.
Lemma flushed:all (fun v=>V.check_value_target 76070%num [::false]
 (V.run_value_flow (controls (from_nat 3 1) v [::true]) go)) (words 1).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary nodes.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem clear :
 Store.acc 80153%num s=zeros 3 -> Store.acc 80174%num s=[::true] ->
 is_zero (Store.acc 8981%num s)=true.
Proof.
 move=> Idle Input.
 have Live:Store.acc 76071%num s<>[::false].
 { move=> Off.
   have [TA A]:=a80366 snap. have [TB B]:=a80243 snap.
   have Facts:V.frontier_facts te s (seed (Store.acc 80366%num s) (Store.acc 80243%num s)).
   { constructor;first exact (conj (wire snap _ _ t80153) Idle).
     constructor;first exact (conj (wire snap _ _ t76071) Off).
     constructor;first exact (conj TA Logic.eq_refl).
     constructor;first exact (conj TB Logic.eq_refl). constructor. }
   have Tested:=allP (allP result _ (listed _ _ A)) _ (listed _ _ B).
   have Stop:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ checked) Tested.
   rewrite (path_value snap _ _ _ _ p80174) Stop in Input. discriminate. }
 have Unit:=RFJointNoAGates.active snap Live.
 rewrite (proj1 (RFJointFlushLine.both snap)).
 have [a A]:=RFJointClockPins.bit _ (w8351 snap). rewrite A. destruct a;last reflexivity.
 exfalso. apply Live.
 have Facts:V.frontier_facts te s (controls (from_nat 3 1) (Store.acc 8409%num s) [::true]).
 { constructor;first exact (conj (wire snap _ _ t8367) Unit).
   constructor;first exact (conj (wire snap _ _ t8409) Logic.eq_refl).
   constructor;first exact (conj (wire snap _ _ t8351) A). constructor. }
 have Off:=allP flushed _ (listed _ _ (w8409 snap)).
 rewrite (path_value snap _ _ _ _ p76071)
 (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ go_ok) Off).
 reflexivity.
Qed.
End Run.
Print Assumptions clear.
End RFJointFlushStart.
