From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require NutCoreModel NutCoreSegmentCertificates FastKeyCertificates CSRReplayTopoOrder CSRReplayStaticInitial128 CSRReplayMemoryControlTypes.
Module CSRReplayTopoFrames.
Definition initial_types := CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types.
Definition initial_known := CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known.
Definition declared id := match TE.find id initial_types with
 | Some typ => LoCircuit.LoCircuit.explicit typ | None => false end.
Definition nonnode_declared (st : fstmt VarOrder.T) := match st with
 | Sfcnct sink _ | Sinvalid sink => declared sink
 | Smem mem => (read_latency mem == 0) && LoCircuit.LoCircuit.explicit (data_type mem) &&
   all (fun port => (TE.find (en port) initial_types == Some (Fuint 1)) &&
    (TE.find (addr port) initial_types == Some (Fuint 1)) &&
    (TE.find (data port) initial_types == Some (data_type mem))) (reader mem)
 | _ => true end.
Lemma actual_nonnode_declarations : all nonnode_declared NutCoreModel.lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma actual_initial_known_declarations : all declared initial_known = true.
Proof. vm_compute. reflexivity. Qed.
Definition topo_statements := map NutCoreSegmentCertificates.nut_segment_code CSRReplayTopoOrder.CSRReplayTopoOrder.ids.
Lemma actual_topo_target_freshness : FastKeyCertificates.fresh_keys
 (LoFormalNodeEquations.LoFormalNodeEquations.pending_targets topo_statements)
 (FastKeyCertificates.key_set initial_known) = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque initial_types initial_known topo_statements NutCoreModel.lo_module_0_stmts.
Theorem topo_target_invariants : List.NoDup (LoFormalNodeEquations.LoFormalNodeEquations.pending_targets topo_statements) /\
 LoFormalNodeEquations.LoFormalNodeEquations.targets_disjoint_known topo_statements initial_known.
Proof. exact (FastKeyCertificates.fresh_keys_disjoint _ _ actual_topo_target_freshness). Qed.
Lemma declared_lookup id : declared id = true -> exists typ,
 TE.find id initial_types = Some typ /\ LoCircuit.LoCircuit.explicit typ = true.
Proof.
 unfold declared. case Found:(TE.find id initial_types)=>[typ|]; last discriminate.
 move=>Explicit. exists typ. split; [reflexivity|exact Explicit].
Qed.
Theorem connection_initial_type sink body : List.In (@Sfcnct VarOrder.T sink body) NutCoreModel.lo_module_0_stmts ->
 exists typ, TE.find sink initial_types = Some typ /\ LoCircuit.LoCircuit.explicit typ = true.
Proof.
 move=>Member. apply declared_lookup.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ actual_nonnode_declarations Member).
Qed.
Theorem invalid_initial_type sink : List.In (@Sinvalid VarOrder.T sink) NutCoreModel.lo_module_0_stmts ->
 exists typ, TE.find sink initial_types = Some typ /\ LoCircuit.LoCircuit.explicit typ = true.
Proof.
 move=>Member. apply declared_lookup.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ actual_nonnode_declarations Member).
Qed.
Theorem initial_known_type id : List.In id initial_known ->
 exists typ, TE.find id initial_types = Some typ /\ LoCircuit.LoCircuit.explicit typ = true.
Proof.
 move=>Member. apply declared_lookup.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ actual_initial_known_declarations Member).
Qed.
Print Assumptions actual_nonnode_declarations.
Print Assumptions actual_topo_target_freshness.
Print Assumptions initial_known_type.
End CSRReplayTopoFrames.
