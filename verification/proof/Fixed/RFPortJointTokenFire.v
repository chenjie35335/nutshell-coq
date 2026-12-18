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
Module RFJointTokenFire.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Definition nodes:=[::lo_module_0_stmt_98006;lo_module_0_stmt_98007;lo_module_0_stmt_98008;lo_module_0_stmt_99232;lo_module_0_stmt_99233;lo_module_0_stmt_99234;lo_module_0_stmt_99235]. 
Lemma checked: all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed (r v a l t:bool):=[::(3616%num,(Fuint 1,[::r]));(3700%num,(Fuint 1,[::v]));(3542%num,(Fuint 1,[::a]));(3643%num,(Fuint 1,[::l]));(3642%num,(Fuint 1,[::t]))].
Lemma result r v a l t:let table:=V.run_value_flow (seed r v a l t) nodes in
 V.check_value_target 4316%num [::(r && v) || (l || t)] table &&
 V.check_value_target 3625%num [::(v && ~~a) || (l || t)] table.
Proof. destruct r,v,a,l,t;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma values r v a l t:
 V.frontier_facts te s (seed r v a l t) ->
 Store.acc 4316%num s=[::(r && v) || (l || t)] /\
 Store.acc 3625%num s=[::(v && ~~a) || (l || t)].
Proof.
 move=> Facts. have Eq:=equations snap _ checked.
 have /andP[L D]:=result r v a l t. split.
 - exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq L).
 - exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq D).
Qed.
End Run.
Print Assumptions values.
End RFJointTokenFire.
