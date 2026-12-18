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
Module RFJointMulStart.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Lemma t79637:check_wire S.table S.base 79637%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p79637:chain S.table S.base regs 1 79637%num 80117%num [::18624].
Proof. vm_compute;reflexivity. Qed.
Lemma t79617:check_wire S.table S.base 79617%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p79617:chain S.table S.base regs 1 79617%num 79616%num [::19150].
Proof. vm_compute;reflexivity. Qed.
Definition nodes:=[::lo_module_0_stmt_18613].
Lemma checked:all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed (r v:bits):=[::(79637%num,(Fuint 1,r));(79617%num,(Fuint 1,v))].
Definition compute (r v:bits):= [::lsb r && lsb v].
Lemma result:all (fun r=>all (fun v=>V.check_value_target 80109%num (compute r v) (V.run_value_flow (seed r v) nodes)) (words 1)) (words 1).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary nodes.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem actual :
 size (Store.acc 79637%num s) = 1 ->
 size (Store.acc 79617%num s) = 1 ->
 Store.acc 80109%num s=compute (Store.acc 79637%num s) (Store.acc 79617%num s).
Proof.
 move=> Wr Wv.
 have Facts:V.frontier_facts te s (seed (Store.acc 79637%num s) (Store.acc 79617%num s)).
 { constructor; first exact (conj (wire snap _ _ t79637) Logic.eq_refl).
   constructor; first exact (conj (wire snap _ _ t79617) Logic.eq_refl).
  constructor. }
 have Cr:=allP result _ (listed _ _ Wr).
 have Cv:=allP Cr _ (listed _ _ Wv).
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ checked) Cv).
Qed.
End Run.
Print Assumptions actual.
End RFJointMulStart.
