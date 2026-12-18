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
From NutProof Require Import TypeFlowCertificates.
Module RFJointExitCone.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Definition cache:=[::lo_module_0_stmt_99214;lo_module_0_stmt_99218].
Lemma cache_checked : all (check_node dictionary) cache.
Proof. vm_compute;reflexivity. Qed.
Definition cache_seed (v b e:bool):=[::(106%num,(Fuint 1,[::v]));(3714%num,(Fuint 1,[::b]));(3626%num,(Fuint 1,[::e]))].
Lemma cache_result v b e:let t:=V.run_value_flow (cache_seed v b e) cache in
 V.check_value_target 3656%num [::if e then b else v] t.
Proof. destruct v,b,e;vm_compute;reflexivity. Qed.
Definition bypass:=[::lo_module_0_stmt_99214;lo_module_0_stmt_99217].
Lemma bypass_checked : all (check_node dictionary) bypass.
Proof. vm_compute;reflexivity. Qed.
Definition bypass_seed (z e:bool):=[::(92%num,(Fuint 1,[::z]));(3626%num,(Fuint 1,[::e]))].
Lemma bypass_result z e:let t:=V.run_value_flow (bypass_seed z e) bypass in
 V.check_value_target 3588%num [::~~e || z] t.
Proof. destruct z,e;vm_compute;reflexivity. Qed.
Definition ready:=[::lo_module_0_stmt_99214;lo_module_0_stmt_99216].
Lemma ready_checked : all (check_node dictionary) ready.
Proof. vm_compute;reflexivity. Qed.
Definition ready_seed (r e:bool):=[::(3715%num,(Fuint 1,[::r]));(3626%num,(Fuint 1,[::e]))].
Lemma ready_result r e:let t:=V.run_value_flow (ready_seed r e) ready in
 V.check_value_target 3615%num [::if e then r else true] t.
Proof. destruct r,e;vm_compute;reflexivity. Qed.
Definition pipe:=[::lo_module_0_stmt_99197;lo_module_0_stmt_99199;lo_module_0_stmt_99200;lo_module_0_stmt_99201;lo_module_0_stmt_99202].
Lemma pipe_checked : all (check_node dictionary) pipe.
Proof. vm_compute;reflexivity. Qed.
Definition pipe_seed (r b o:bool):=[::(3589%num,(Fuint 1,[::r]));(3714%num,(Fuint 1,[::b]));(3554%num,(Fuint 1,[::b]));(3700%num,(Fuint 1,[::o]));(3715%num,(Fuint 1,[::r]));(76%num,(Fuint 1,[::false]))].
Lemma pipe_result r b o:let t:=V.run_value_flow (pipe_seed r b o) pipe in
 V.check_value_target 3553%num [::if r then o else b] t.
Proof. destruct r,b,o;vm_compute;reflexivity. Qed.
Lemma width:check_type_targets [::3553%num] (Fuint 1)
 (propagate_node_types pipe (frontier_type_table (map (fun x=>(x,Fuint 1)) [::3589%num;3714%num;3554%num;3700%num;3715%num;76%num]))).
Proof. vm_compute;reflexivity. Qed.
End RFJointExitCone.
