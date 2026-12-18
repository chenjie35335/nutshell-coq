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
Module RFJointTokenExitValid.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Definition nodes:=[::lo_module_0_stmt_97982;lo_module_0_stmt_97983;lo_module_0_stmt_97989;lo_module_0_stmt_97990]. 
Lemma checked: all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed (g h p q u:bool):=[::(4947%num,(Fuint 1,[::g]));(4936%num,(Fuint 1,[::h]));(4954%num,(Fuint 1,[::p]));(4953%num,(Fuint 1,[::q]));(3622%num,(Fuint 1,[::u]))].
Lemma result g h p q u:let t:=V.run_value_flow (seed g h p q u) nodes in
 V.check_value_target 4325%num [::u && (if h && ~~g then p else q)] t.
Proof. destruct g,h,p,q,u;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma values g h p q u:
 V.frontier_facts te s (seed g h p q u) ->
 Store.acc 4325%num s=[::u && (if h && ~~g then p else q)].
Proof.
 move=> Facts. have Eq:=equations snap _ checked.
 have L:=result g h p q u.
 - exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq L).
Qed.
End Run.
Print Assumptions values.
End RFJointTokenExitValid.
