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
Module RFJointMulInput.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Definition nodes:=[::lo_module_0_stmt_23009;lo_module_0_stmt_23010;lo_module_0_stmt_23011;lo_module_0_stmt_23012;lo_module_0_stmt_23126].
Lemma checked:all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed (u v f:bits):=[::(8367%num,(Fuint 3,u));(8409%num,(Fuint 1,v));(8351%num,(Fuint 1,f))].
Definition compute (u v f:bits):= [::(u == from_nat 3 2) && (lsb v && ~~lsb f)].
Lemma result:all (fun u=>all (fun v=>all (fun f=>V.check_value_target 76048%num (compute u v f) (V.run_value_flow (seed u v f) nodes)) (words 1)) (words 1)) (words 3).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary nodes.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem actual :
 size (Store.acc 8367%num s) = 3 ->
 size (Store.acc 8409%num s) = 1 ->
 size (Store.acc 8351%num s) = 1 ->
 Store.acc 76048%num s=compute (Store.acc 8367%num s) (Store.acc 8409%num s) (Store.acc 8351%num s).
Proof.
 move=> Wu Wv Wf.
 have Facts:V.frontier_facts te s (seed (Store.acc 8367%num s) (Store.acc 8409%num s) (Store.acc 8351%num s)).
 { constructor; first exact (conj (wire snap _ _ t8367) Logic.eq_refl).
   constructor; first exact (conj (wire snap _ _ t8409) Logic.eq_refl).
   constructor; first exact (conj (wire snap _ _ t8351) Logic.eq_refl).
  constructor. }
 have Cu:=allP result _ (listed _ _ Wu).
 have Cv:=allP Cu _ (listed _ _ Wv).
 have Cf:=allP Cv _ (listed _ _ Wf).
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ checked) Cf).
Qed.
End Run.
Print Assumptions actual.
End RFJointMulInput.
