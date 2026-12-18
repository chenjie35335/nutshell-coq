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
From NutFixed Require Import RFPortJointEntry.
Module RFJointMulArm.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Lemma t76049:check_wire S.table S.base 76049%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p76049:chain S.table S.base regs 1 76049%num 76048%num [::23532].
Proof. vm_compute;reflexivity. Qed.
Lemma t76045:check_wire S.table S.base 76045%num 7.
Proof. vm_compute;reflexivity. Qed.
Lemma p76045:chain S.table S.base regs 7 76045%num 8366%num [::23535].
Proof. vm_compute;reflexivity. Qed.
Definition nodes:=[::lo_module_0_stmt_19049;lo_module_0_stmt_19108;lo_module_0_stmt_19109].
Lemma checked:all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed (v x:bits):=[::(76049%num,(Fuint 1,v));(76045%num,(Fuint 7,x))].
Definition compute (v x:bits):= [::lsb v && ~~nth false x 2].
Lemma result:all (fun v=>all (fun x=>V.check_value_target 79616%num (compute v x) (V.run_value_flow (seed v x) nodes)) (words 7)) (words 1).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary nodes.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem actual :
 size (Store.acc 76049%num s) = 1 ->
 size (Store.acc 76045%num s) = 7 ->
 Store.acc 79616%num s=compute (Store.acc 76049%num s) (Store.acc 76045%num s).
Proof.
 move=> Wv Wx.
 have Facts:V.frontier_facts te s (seed (Store.acc 76049%num s) (Store.acc 76045%num s)).
 { constructor; first exact (conj (wire snap _ _ t76049) Logic.eq_refl).
   constructor; first exact (conj (wire snap _ _ t76045) Logic.eq_refl).
  constructor. }
 have Cv:=allP result _ (listed _ _ Wv).
 have Cx:=allP Cv _ (listed _ _ Wx).
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ checked) Cx).
Qed.
End Run.
Print Assumptions actual.
End RFJointMulArm.
