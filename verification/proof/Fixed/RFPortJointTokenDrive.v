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
From NutFixed Require Import RFPortJointClockPins RFPortJointPageTypes RFPortJointBits.
Module RFJointTokenDrive.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Definition nodes:=[::lo_module_0_stmt_99181;lo_module_0_stmt_99184]. 
Lemma checked: all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed (f a g:bool):=[::(3731%num,(Fuint 1,[::f]));(3566%num,(Fuint 1,[::a]));(3729%num,(Fuint 1,[::g]))].
Lemma result f a g:let t:=V.run_value_flow (seed f a g) nodes in
 V.check_value_target 3727%num [::g || (a && ~~f)] t.
Proof. destruct f,a,g;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma values f a g:
 V.frontier_facts te s (seed f a g) ->
 Store.acc 3727%num s=[::g || (a && ~~f)].
Proof.
 move=> Facts. have Eq:=equations snap _ checked.
 have L:=result f a g.
 - exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq L).
Qed.
End Run.
Print Assumptions values.
End RFJointTokenDrive.
