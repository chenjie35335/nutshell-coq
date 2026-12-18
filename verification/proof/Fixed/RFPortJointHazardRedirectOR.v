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
Module RFJointHazardRedirectOR.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Definition nodes:=[::lo_module_0_stmt_20844;lo_module_0_stmt_20845]. 
Lemma checked: all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed (v r z:bool):=[::(77895%num,(Fuint 1,[::v]));(78459%num,(Fuint 1,[::r]));(78351%num,(Fuint 1,[::z]))].
Lemma result v r z:let t:=V.run_value_flow (seed v r z) nodes in
 V.check_value_target 76942%num [::(r || v) || z] t.
Proof. destruct v,r,z;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma values v r z:
 V.frontier_facts te s (seed v r z) ->
 Store.acc 76942%num s=[::(r || v) || z].
Proof.
 move=> Facts. have Eq:=equations snap _ checked.
 have L:=result v r z.
 - exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq L).
Qed.
End Run.
Print Assumptions values.
End RFJointHazardRedirectOR.
