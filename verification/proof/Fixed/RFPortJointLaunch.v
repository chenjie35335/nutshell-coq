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
Module RFJointLaunch.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Lemma t80153:check_wire S.table S.base 80153%num 3.
Proof. vm_compute;reflexivity. Qed.
Lemma t80174:check_wire S.table S.base 80174%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p80174:chain S.table S.base regs 1 80174%num 80173%num [::18552].
Proof. vm_compute;reflexivity. Qed.
Definition nodes:=[::lo_module_0_stmt_18332;lo_module_0_stmt_18337;lo_module_0_stmt_18482].
Lemma checked:all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed a b:=[::(80153%num,(Fuint 3,zeros 3));(76071%num,(Fuint 1,[::false]));
 (80366%num,(Fuint 1,a));(80243%num,(Fuint 1,b))].
Lemma result:all (fun a=>all (fun b=>V.check_value_target 80173%num [::false] (V.run_value_flow (seed a b) nodes))
 (words 1)) (words 1).
Proof. vm_compute;reflexivity. Qed.
Lemma quiet:all (fun f=>V.check_value_target 76070%num [::false]
 (V.run_value_flow (controls (from_nat 3 1) [::false] f) go)) (words 1).
Proof. vm_compute;reflexivity. Qed.
Lemma m80366:check_node dictionary lo_module_0_stmt_18336.
Proof. vm_compute;reflexivity. Qed.
Lemma m80243:check_node dictionary lo_module_0_stmt_18472.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma a80243:TE.vtyp 80243%num te=Fuint 1 /\ size (Store.acc 80243%num s) = 1.
Proof.
 have Y:=RFJointLaunchTypes.typed snap 80243%num (Fuint 1) ltac:(unfold RFJointLaunchTypes.targets;cbn [List.In];tauto).
 have [A [word [_ Eq]]]:=S.nodes snap _ _ (find_member _ m80243).
 split;first exact Y. rewrite Eq -A Y T.fit_uint_low. by rewrite size_low.
Qed.
Lemma a80366:TE.vtyp 80366%num te=Fuint 1 /\ size (Store.acc 80366%num s) = 1.
Proof.
 have Y:=RFJointLaunchTypes.typed snap 80366%num (Fuint 1) ltac:(unfold RFJointLaunchTypes.targets;cbn [List.In];tauto).
 have [A [word [_ Eq]]]:=S.nodes snap _ _ (find_member _ m80366).
 split;first exact Y. rewrite Eq -A Y T.fit_uint_low. by rewrite size_low.
Qed.
Theorem accepted :
 Store.acc 80153%num s=zeros 3 -> Store.acc 80174%num s=[::true] ->
 is_zero (Store.acc 8409%num s)=false /\ Store.acc 8367%num s=from_nat 3 1.
Proof.
 move=> Idle Input.
 have Live:Store.acc 76071%num s<>[::false].
 { move=> Off.
   have [TA A]:=a80366. have [TB B]:=a80243.
   have Facts:V.frontier_facts te s (seed (Store.acc 80366%num s) (Store.acc 80243%num s)).
   { constructor;first exact (conj (wire snap _ _ t80153) Idle).
     constructor;first exact (conj (wire snap _ _ t76071) Off).
     constructor;first exact (conj TA Logic.eq_refl).
     constructor;first exact (conj TB Logic.eq_refl). constructor. }
   have Tested:=allP (allP result _ (listed _ _ A)) _ (listed _ _ B).
   have Stop:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ checked) Tested.
   rewrite (path_value snap _ _ _ _ p80174) Stop in Input. discriminate. }
 have Unit:=RFJointNoAGates.active snap Live.
 split;last exact Unit.
 have [a A]:=RFJointClockPins.bit _ (w8409 snap). rewrite A. destruct a;first reflexivity.
 exfalso. apply Live.
 have Facts:V.frontier_facts te s (controls (from_nat 3 1) [::false] (Store.acc 8351%num s)).
 { constructor;first exact (conj (wire snap _ _ t8367) Unit).
   constructor;first exact (conj (wire snap _ _ t8409) A).
   constructor;first exact (conj (wire snap _ _ t8351) Logic.eq_refl). constructor. }
 have Off:=allP quiet _ (listed _ _ (w8351 snap)).
 rewrite (path_value snap _ _ _ _ p76071)
 (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ go_ok) Off).
 reflexivity.
Qed.
End Run.
Print Assumptions accepted.
End RFJointLaunch.
