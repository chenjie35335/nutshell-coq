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
Module RFJointTokenCapture.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Definition nodes:=[::lo_module_0_stmt_99182;lo_module_0_stmt_99183;lo_module_0_stmt_99214;lo_module_0_stmt_99219]. 
Lemma checked: all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed (v r z e:bool):=[::(106%num,(Fuint 1,[::v]));(3713%num,(Fuint 1,[::r]));(92%num,(Fuint 1,[::z]));(3626%num,(Fuint 1,[::e]))].
Lemma result v r z e:let t:=V.run_value_flow (seed v r z e) nodes in
 V.check_value_target 3729%num [::v && r && e] t &&
 V.check_value_target 3657%num [::if e then r else z] t.
Proof. destruct v,r,z,e;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma values v r z e:
 V.frontier_facts te s (seed v r z e) ->
 Store.acc 3729%num s=[::v && r && e] /\
 Store.acc 3657%num s=[::if e then r else z].
Proof.
 move=> Facts. have Eq:=equations snap _ checked.
 have /andP[L D]:=result v r z e. split.
 - exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq L).
 - exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq D).
Qed.
End Run.
Print Assumptions values.
End RFJointTokenCapture.
