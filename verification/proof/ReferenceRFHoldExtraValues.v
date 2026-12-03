From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets ReferenceAddRDValueFlow.
Definition reference_hold_extra_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_23951;lo_module_0_stmt_23952;lo_module_0_stmt_23953;lo_module_0_stmt_23954;lo_module_0_stmt_23955;lo_module_0_stmt_23956;lo_module_0_stmt_23957;lo_module_0_stmt_25125;lo_module_0_stmt_25126;lo_module_0_stmt_25128;lo_module_0_stmt_25129;lo_module_0_stmt_24238;lo_module_0_stmt_24239;lo_module_0_stmt_24242;lo_module_0_stmt_24243;lo_module_0_stmt_24246;lo_module_0_stmt_24247;lo_module_0_stmt_24250;lo_module_0_stmt_24251;lo_module_0_stmt_24254;lo_module_0_stmt_24255;lo_module_0_stmt_24258;lo_module_0_stmt_24259;lo_module_0_stmt_24262;lo_module_0_stmt_24263;lo_module_0_stmt_24266;lo_module_0_stmt_24267;lo_module_0_stmt_24270;lo_module_0_stmt_24271].
Definition reference_hold_extra_result := ValueFlowCertificates.ValueFlowCertificates.run_value_flow reference_add_rd_flow_frontier reference_hold_extra_nodes.
Strategy -100 [reference_hold_extra_result].
Lemma reference_hold_extra_certificate : all (fun id => ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target id (Fuint 1) [::false] reference_hold_extra_result) [::(26351%num);(33911%num);(33982%num);(34051%num);(34128%num);(34203%num);(34278%num);(34352%num);(34426%num);(34500%num);(34575%num);(34651%num)] = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque reference_hold_extra_nodes.
Theorem reference_hold_extra_values choices phase path te store identifier :
 TE.vtyp (14936%num) te = Fuint 32 -> TE.vtyp (9772%num) te = Fuint 1 ->
 Store.acc (14936%num) store = from_nat 32 3211443 -> Store.acc (9772%num) store = [::true] ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) reference_hold_extra_nodes ->
 List.In identifier  [::(26351%num);(33911%num);(33982%num);(34051%num);(34128%num);(34203%num);(34278%num);(34352%num);(34426%num);(34500%num);(34575%num);(34651%num)] ->
 TE.vtyp identifier te = Fuint 1 /\ Store.acc identifier store = [::false].
Proof.
 move=> InstType ValidType Instruction Valid Equations Member.
 have Frontiers : ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store reference_add_rd_flow_frontier.
 { constructor; first by split. constructor; [by split|constructor]. }
 have Check := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ reference_hold_extra_certificate Member.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound
 reference_add_rd_flow_frontier reference_hold_extra_nodes identifier (Fuint 1) [::false]
 choices phase path te store Frontiers Equations Check).
Qed.
Print Assumptions reference_hold_extra_values.
