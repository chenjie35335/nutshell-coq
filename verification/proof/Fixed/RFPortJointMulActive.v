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
Module RFJointMulActive.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Lemma t79627:check_wire S.table S.base 79627%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p79627:chain S.table S.base regs 1 79627%num 80106%num [::18625].
Proof. vm_compute;reflexivity. Qed.
Lemma t79617:check_wire S.table S.base 79617%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p79617:chain S.table S.base regs 1 79617%num 79616%num [::19150].
Proof. vm_compute;reflexivity. Qed.
Lemma t80104:check_wire S.table S.base 80104%num 1.
Proof. vm_compute;reflexivity. Qed.
Definition nodes:=[::lo_module_0_stmt_18619;lo_module_0_stmt_18620;lo_module_0_stmt_18621;lo_module_0_stmt_18622].
Lemma checked:all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed (d v b:bits):=[::(79627%num,(Fuint 1,d));(79617%num,(Fuint 1,v));(80104%num,(Fuint 1,b))].
Definition compute (d v b:bits):= [::~~lsb d && (lsb v || lsb b)].
Lemma result:all (fun d=>all (fun v=>all (fun b=>V.check_value_target 80103%num (compute d v b) (V.run_value_flow (seed d v b) nodes)) (words 1)) (words 1)) (words 1).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary nodes.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem actual :
 size (Store.acc 79627%num s) = 1 ->
 size (Store.acc 79617%num s) = 1 ->
 size (Store.acc 80104%num s) = 1 ->
 Store.acc 80103%num s=compute (Store.acc 79627%num s) (Store.acc 79617%num s) (Store.acc 80104%num s).
Proof.
 move=> Wd Wv Wb.
 have Facts:V.frontier_facts te s (seed (Store.acc 79627%num s) (Store.acc 79617%num s) (Store.acc 80104%num s)).
 { constructor; first exact (conj (wire snap _ _ t79627) Logic.eq_refl).
   constructor; first exact (conj (wire snap _ _ t79617) Logic.eq_refl).
   constructor; first exact (conj (wire snap _ _ t80104) Logic.eq_refl).
  constructor. }
 have Cd:=allP result _ (listed _ _ Wd).
 have Cv:=allP Cd _ (listed _ _ Wv).
 have Cb:=allP Cv _ (listed _ _ Wb).
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ checked) Cb).
Qed.
End Run.
Print Assumptions actual.
End RFJointMulActive.
