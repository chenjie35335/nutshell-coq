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
Module RFJointDivTerminal.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Lemma t79712:check_wire S.table S.base 79712%num 6.
Proof. vm_compute;reflexivity. Qed.
Definition nodes:=[::lo_module_0_stmt_19013].
Lemma checked:all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed (cnt:bits):=[::(79712%num,(Fuint 6,cnt))].
Definition compute (cnt:bits):= [::cnt==from_nat 6 63].
Lemma result:all (fun cnt=>V.check_value_target 79757%num (compute cnt) (V.run_value_flow (seed cnt) nodes)) (words 6).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary nodes.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem actual :
 size (Store.acc 79712%num s) = 6 ->
 Store.acc 79757%num s=compute (Store.acc 79712%num s).
Proof.
 move=> Wcnt.
 have Facts:V.frontier_facts te s (seed (Store.acc 79712%num s)).
 { constructor; first exact (conj (wire snap _ _ t79712) Logic.eq_refl).
  constructor. }
 have Ccnt:=allP result _ (listed _ _ Wcnt).
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ checked) Ccnt).
Qed.
End Run.
Print Assumptions actual.
End RFJointDivTerminal.
