From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalNodeEquations.
From NutProof Require NutCoreModel NutCoreMemoryReadTransport FastLoEvaluation CSRReplayConnectionReadiness CSRReplayMemoryClockValues CSRReplayRuntimeChecks CSRReplayFullKnownCoverage CSRReplayReadyOrder CSRReplayStaticInitial128.
Module CSRReplayMemoryEdgeReadiness.
Definition writer_fields (port : fwriter_port VarOrder.T) := [::addr0 port;data0 port;en0 port;clk0 port;mask port].
Definition reader_fields (port : freader_port VarOrder.T) := [::addr port;en port;clk port].
Definition edge_ready (st : fstmt VarOrder.T) := match st with Smem mem =>
 all (fun port => FastLoEvaluation.fast_all_known (writer_fields port) CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.possible_cache) (writer mem) &&
 all (fun port => FastLoEvaluation.fast_all_known (reader_fields port) CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.possible_cache) (reader mem) | _ => false end.
Lemma actual_edge_readiness : all edge_ready NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreModel.lo_module_0_stmts CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known LoCircuit.LoCircuit.pending LoFormalNodeEquations.LoFormalNodeEquations.pending_targets CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.possible_known CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.possible_cache.
Lemma memory_possible mem : List.In (@Smem VarOrder.T mem) NutCoreModel.lo_module_0_stmts ->
 all (fun port => LoCircuit.LoCircuit.all_known (writer_fields port) CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.possible_known) (writer mem) = true /\
 all (fun port => LoCircuit.LoCircuit.all_known (reader_fields port) CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.possible_known) (reader mem) = true.
Proof.
 intro Member.
 have Compact:=CSRReplayMemoryClockValues.CSRReplayMemoryClockValues.memory_member mem Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ actual_edge_readiness Compact.
 move/andP:Check=>[Writers Readers]. split.
 - apply CSRReplayRuntimeChecks.CSRReplayRuntimeChecks.all_from_members. intros port Port.
   have Ready:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Writers Port.
   rewrite (FastLoEvaluation.fast_all_known_correct (writer_fields port) CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.possible_known CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.possible_cache CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.possible_cache_agrees) in Ready. exact Ready.
 - apply CSRReplayRuntimeChecks.CSRReplayRuntimeChecks.all_from_members. intros port Port.
   have Ready:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Readers Port.
   rewrite (FastLoEvaluation.fast_all_known_correct (reader_fields port) CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.possible_known CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.possible_cache CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.possible_cache_agrees) in Ready. exact Ready.
Qed.
Theorem actual_edge_ready choices phase path modules memories reads child fuel known store types children final_store final_types final_known final_children :
 List.incl CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known known ->
 LoFormalCircuit.LoFormalCircuit.settle choices phase path modules memories reads child fuel (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) known store types children = Some (final_store,final_types,final_known,final_children) ->
 forall mem, List.In (@Smem VarOrder.T mem) NutCoreModel.lo_module_0_stmts ->
 all (fun port => LoCircuit.LoCircuit.all_known (writer_fields port) final_known) (writer mem) &&
 all (fun port => LoCircuit.LoCircuit.all_known (reader_fields port) final_known) (reader mem) = true.
Proof.
 intros Seed Run mem Member.
 have Coverage:=CSRReplayFullKnownCoverage.CSRReplayFullKnownCoverage.actual_settle_covers choices phase path modules memories reads child fuel known store types children final_store final_types final_known final_children Run.
 have Included:=CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.known_graph_included known final_known Seed (proj1 Coverage) (proj2 Coverage).
 have [Writers Readers]:=memory_possible mem Member. apply/andP. split.
 - apply CSRReplayRuntimeChecks.CSRReplayRuntimeChecks.all_from_members. intros port Port.
   exact (CSRReplayReadyOrder.CSRReplayReadyOrder.all_known_monotone _ _ _ Included (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Writers Port)).
 - apply CSRReplayRuntimeChecks.CSRReplayRuntimeChecks.all_from_members. intros port Port.
   exact (CSRReplayReadyOrder.CSRReplayReadyOrder.all_known_monotone _ _ _ Included (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Readers Port)).
Qed.
Print Assumptions actual_edge_readiness.
Print Assumptions actual_edge_ready.
End CSRReplayMemoryEdgeReadiness.
