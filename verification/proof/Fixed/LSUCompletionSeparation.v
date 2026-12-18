From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution LSUResponseTransition LSUResponsePredecessor LSUResponseStateCone LSUResponseOutput.
From NutFixed Require Import LSUNormalCompletion LSUResponseRegister.
Module LSUCompletionSeparation.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem idle_after choices init start xs p0 p1 previous input state next_input next_state
 (v:edge_view choices p0 previous input state)(w:edge_view choices p1 state next_input next_state):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 80464%num(lane_store v)=[::false] ->
 Store.acc 80187%num(lane_store v)=[::false] ->
 Store.acc 80186%num(lane_store v)=[::false] ->
 Store.acc 80472%num(lane_store v)=[::true] ->
 Store.acc 80458%num(lane_store w)=zeros 2.
Proof.
 move=> Init Trace PF LMA SMA Done.
 rewrite(LSUResponseRegister.LSUResponseRegister.current_carry w (view_state v)(view_root v)).
 exact(LSUNormalCompletion.LSUNormalCompletion.clears choices init start xs p0 previous input state v Init Trace PF LMA SMA Done).
Qed.
Theorem no_wait_after choices init start xs p0 p1 previous input state next_input next_state
 (v:edge_view choices p0 previous input state)(w:edge_view choices p1 state next_input next_state):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 80464%num(lane_store v)=[::false] ->
 Store.acc 80187%num(lane_store v)=[::false] ->
 Store.acc 80186%num(lane_store v)=[::false] ->
 Store.acc 80472%num(lane_store v)=[::true] ->
 Store.acc 80458%num(lane_store w)<>[::false;true].
Proof.
 move=> Init Trace PF LMA SMA Done.
 rewrite(idle_after choices init start xs p0 p1 previous input state next_input next_state v w Init Trace PF LMA SMA Done).
 discriminate.
Qed.
Print Assumptions idle_after.
Print Assumptions no_wait_after.
End LSUCompletionSeparation.
