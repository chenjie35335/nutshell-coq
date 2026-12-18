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
Module RFJointMulReady.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Lemma t80104:check_wire S.table S.base 80104%num 1.
Proof. vm_compute;reflexivity. Qed.
Definition nodes:=[::lo_module_0_stmt_18623].
Lemma checked:all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed (b:bits):=[::(80104%num,(Fuint 1,b))].
Definition compute (b:bits):= [::~~lsb b].
Lemma result:all (fun b=>V.check_value_target 80117%num (compute b) (V.run_value_flow (seed b) nodes)) (words 1).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary nodes.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem actual :
 size (Store.acc 80104%num s) = 1 ->
 Store.acc 80117%num s=compute (Store.acc 80104%num s).
Proof.
 move=> Wb.
 have Facts:V.frontier_facts te s (seed (Store.acc 80104%num s)).
 { constructor; first exact (conj (wire snap _ _ t80104) Logic.eq_refl).
  constructor. }
 have Cb:=allP result _ (listed _ _ Wb).
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ checked) Cb).
Qed.
End Run.
Print Assumptions actual.
End RFJointMulReady.
