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
Module RFJointMulFun.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Lemma t76045:check_wire S.table S.base 76045%num 7.
Proof. vm_compute;reflexivity. Qed.
Lemma p76045:chain S.table S.base regs 7 76045%num 8366%num [::23535].
Proof. vm_compute;reflexivity. Qed.
Definition nodes:=[::lo_module_0_stmt_19049].
Lemma checked:all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed (x:bits):=[::(76045%num,(Fuint 7,x))].
Definition compute (x:bits):= [::nth false x 2].
Lemma result:all (fun x=>V.check_value_target 79597%num (compute x) (V.run_value_flow (seed x) nodes)) (words 7).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary nodes.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem actual :
 size (Store.acc 76045%num s) = 7 ->
 Store.acc 79597%num s=compute (Store.acc 76045%num s).
Proof.
 move=> Wx.
 have Facts:V.frontier_facts te s (seed (Store.acc 76045%num s)).
 { constructor; first exact (conj (wire snap _ _ t76045) Logic.eq_refl).
  constructor. }
 have Cx:=allP result _ (listed _ _ Wx).
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ checked) Cx).
Qed.
End Run.
Print Assumptions actual.
End RFJointMulFun.
