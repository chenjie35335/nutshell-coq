From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MDUMultiplierInitialization MDURegisterTransport ActualFlatEdgeView ActualRegisterLane MDUMultiplierRegister44893 MDUMultiplierRegister44892 MDUMultiplierRegister44890 MDUMultiplierRegister44891 MDUMultiplierBusyRegister.
Module MDUMultiplierFirstCycle.
Theorem control_zero choices initial_inputs initial phase inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
Store.acc 44893%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
Store.acc 44892%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
Store.acc 44890%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
Store.acc 44891%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
Store.acc 44889%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Run.
 have[root[Root Zero]]:=MDUMultiplierInitialization.MDUMultiplierInitialization.initial_control_zero choices initial_inputs initial Run.
 repeat split.
 - rewrite(MDURegisterTransport.MDURegisterTransport.current_carry view 44893%num(Fuint 1)44404%num MDUMultiplierRegister44893.MDUMultiplierRegister44893.dp MDUMultiplierRegister44893.MDUMultiplierRegister44893.ds root Root MDUMultiplierRegister44893.MDUMultiplierRegister44893.declaration MDUMultiplierRegister44893.MDUMultiplierRegister44893.after MDUMultiplierRegister44893.MDUMultiplierRegister44893.pending_frame). tauto.
 - rewrite(MDURegisterTransport.MDURegisterTransport.current_carry view 44892%num(Fuint 1)44404%num MDUMultiplierRegister44892.MDUMultiplierRegister44892.dp MDUMultiplierRegister44892.MDUMultiplierRegister44892.ds root Root MDUMultiplierRegister44892.MDUMultiplierRegister44892.declaration MDUMultiplierRegister44892.MDUMultiplierRegister44892.after MDUMultiplierRegister44892.MDUMultiplierRegister44892.pending_frame). tauto.
 - rewrite(MDURegisterTransport.MDURegisterTransport.current_carry view 44890%num(Fuint 1)44404%num MDUMultiplierRegister44890.MDUMultiplierRegister44890.dp MDUMultiplierRegister44890.MDUMultiplierRegister44890.ds root Root MDUMultiplierRegister44890.MDUMultiplierRegister44890.declaration MDUMultiplierRegister44890.MDUMultiplierRegister44890.after MDUMultiplierRegister44890.MDUMultiplierRegister44890.pending_frame). tauto.
 - rewrite(MDURegisterTransport.MDURegisterTransport.current_carry view 44891%num(Fuint 1)44404%num MDUMultiplierRegister44891.MDUMultiplierRegister44891.dp MDUMultiplierRegister44891.MDUMultiplierRegister44891.ds root Root MDUMultiplierRegister44891.MDUMultiplierRegister44891.declaration MDUMultiplierRegister44891.MDUMultiplierRegister44891.after MDUMultiplierRegister44891.MDUMultiplierRegister44891.pending_frame). tauto.
 - rewrite(MDURegisterTransport.MDURegisterTransport.current_carry view 44889%num(Fuint 1)44404%num MDUMultiplierBusyRegister.MDUMultiplierBusyRegister.dp MDUMultiplierBusyRegister.MDUMultiplierBusyRegister.ds root Root MDUMultiplierBusyRegister.MDUMultiplierBusyRegister.declaration MDUMultiplierBusyRegister.MDUMultiplierBusyRegister.after MDUMultiplierBusyRegister.MDUMultiplierBusyRegister.pending_frame). tauto.
Qed.
Print Assumptions control_zero.
End MDUMultiplierFirstCycle.
