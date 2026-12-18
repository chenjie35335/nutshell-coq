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
Module RFJointMulAccept.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Lemma t76045:check_wire S.table S.base 76045%num 7.
Proof. vm_compute;reflexivity. Qed.
Lemma p76045:chain S.table S.base regs 7 76045%num 8366%num [::23535].
Proof. vm_compute;reflexivity. Qed.
Lemma t79638:check_wire S.table S.base 79638%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p79638:chain S.table S.base regs 1 79638%num 79727%num [::19039].
Proof. vm_compute;reflexivity. Qed.
Lemma t79637:check_wire S.table S.base 79637%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p79637:chain S.table S.base regs 1 79637%num 80117%num [::18624].
Proof. vm_compute;reflexivity. Qed.
Definition nodes:=[::lo_module_0_stmt_19049;lo_module_0_stmt_19130].
Lemma checked:all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed (x r m:bits):=[::(76045%num,(Fuint 7,x));(79638%num,(Fuint 1,r));(79637%num,(Fuint 1,m))].
Definition compute (x r m:bits):= [::if nth false x 2 then lsb r else lsb m].
Lemma result:all (fun x=>all (fun r=>all (fun m=>V.check_value_target 79623%num (compute x r m) (V.run_value_flow (seed x r m) nodes)) (words 1)) (words 1)) (words 7).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary nodes.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem actual :
 size (Store.acc 76045%num s) = 7 ->
 size (Store.acc 79638%num s) = 1 ->
 size (Store.acc 79637%num s) = 1 ->
 Store.acc 79623%num s=compute (Store.acc 76045%num s) (Store.acc 79638%num s) (Store.acc 79637%num s).
Proof.
 move=> Wx Wr Wm.
 have Facts:V.frontier_facts te s (seed (Store.acc 76045%num s) (Store.acc 79638%num s) (Store.acc 79637%num s)).
 { constructor; first exact (conj (wire snap _ _ t76045) Logic.eq_refl).
   constructor; first exact (conj (wire snap _ _ t79638) Logic.eq_refl).
   constructor; first exact (conj (wire snap _ _ t79637) Logic.eq_refl).
  constructor. }
 have Cx:=allP result _ (listed _ _ Wx).
 have Cr:=allP Cx _ (listed _ _ Wr).
 have Cm:=allP Cr _ (listed _ _ Wm).
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ checked) Cm).
Qed.
End Run.
Print Assumptions actual.
End RFJointMulAccept.
