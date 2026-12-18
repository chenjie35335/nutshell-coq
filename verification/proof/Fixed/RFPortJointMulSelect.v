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
Module RFJointMulSelect.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Lemma t79624:check_wire S.table S.base 79624%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p79624:chain S.table S.base regs 1 79624%num 79623%num [::19144].
Proof. vm_compute;reflexivity. Qed.
Lemma t76049:check_wire S.table S.base 76049%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p76049:chain S.table S.base regs 1 76049%num 76048%num [::23532].
Proof. vm_compute;reflexivity. Qed.
Lemma t76045:check_wire S.table S.base 76045%num 7.
Proof. vm_compute;reflexivity. Qed.
Lemma p76045:chain S.table S.base regs 7 76045%num 8366%num [::23535].
Proof. vm_compute;reflexivity. Qed.
Lemma t79598:check_wire S.table S.base 79598%num 1.
Proof. vm_compute;reflexivity. Qed.
Definition nodes:=[::lo_module_0_stmt_19049;lo_module_0_stmt_19127;lo_module_0_stmt_19129].
Lemma checked:all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed (r v x m:bits):=[::(79624%num,(Fuint 1,r));(76049%num,(Fuint 1,v));(76045%num,(Fuint 7,x));(79598%num,(Fuint 1,m))].
Definition compute (r v x m:bits):= [::if lsb r && lsb v then nth false x 2 else lsb m].
Lemma result:all (fun r=>all (fun v=>all (fun x=>all (fun m=>V.check_value_target 79636%num (compute r v x m) (V.run_value_flow (seed r v x m) nodes)) (words 1)) (words 7)) (words 1)) (words 1).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary nodes.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem actual :
 size (Store.acc 79624%num s) = 1 ->
 size (Store.acc 76049%num s) = 1 ->
 size (Store.acc 76045%num s) = 7 ->
 size (Store.acc 79598%num s) = 1 ->
 Store.acc 79636%num s=compute (Store.acc 79624%num s) (Store.acc 76049%num s) (Store.acc 76045%num s) (Store.acc 79598%num s).
Proof.
 move=> Wr Wv Wx Wm.
 have Facts:V.frontier_facts te s (seed (Store.acc 79624%num s) (Store.acc 76049%num s) (Store.acc 76045%num s) (Store.acc 79598%num s)).
 { constructor; first exact (conj (wire snap _ _ t79624) Logic.eq_refl).
   constructor; first exact (conj (wire snap _ _ t76049) Logic.eq_refl).
   constructor; first exact (conj (wire snap _ _ t76045) Logic.eq_refl).
   constructor; first exact (conj (wire snap _ _ t79598) Logic.eq_refl).
  constructor. }
 have Cr:=allP result _ (listed _ _ Wr).
 have Cv:=allP Cr _ (listed _ _ Wv).
 have Cx:=allP Cv _ (listed _ _ Wx).
 have Cm:=allP Cx _ (listed _ _ Wm).
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ checked) Cm).
Qed.
End Run.
Print Assumptions actual.
End RFJointMulSelect.
