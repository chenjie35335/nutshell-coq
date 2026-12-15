From NutTLBProtocol Require Import ProtocolBindings.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From firrtl Require Import LoFormalVerification LoVerification.
From NutProof Require Import NutCoreModel X0TypeEnvironment.
Module ProtocolGuards.




Lemma assert0_guard_abstract_type : NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types (4226%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma assert0_canonical_guard_type : TE.vtyp (4226%num) NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types = Fuint 1.
Proof.
 unfold NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types. have Positive := NutProof.X0TypeEnvironment.X0TypeEnvironment.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite NutProof.X0TypeEnvironment.X0TypeEnvironment.complete_types_last.
 have Fact := NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types_sound (4226%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite assert0_guard_abstract_type in Fact. exact Fact.
Qed.
Lemma assert1_guard_abstract_type : NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types (4229%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma assert1_canonical_guard_type : TE.vtyp (4229%num) NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types = Fuint 1.
Proof.
 unfold NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types. have Positive := NutProof.X0TypeEnvironment.X0TypeEnvironment.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite NutProof.X0TypeEnvironment.X0TypeEnvironment.complete_types_last.
 have Fact := NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types_sound (4229%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite assert1_guard_abstract_type in Fact. exact Fact.
Qed.
Lemma assert2_guard_abstract_type : NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types (4231%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma assert2_canonical_guard_type : TE.vtyp (4231%num) NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types = Fuint 1.
Proof.
 unfold NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types. have Positive := NutProof.X0TypeEnvironment.X0TypeEnvironment.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite NutProof.X0TypeEnvironment.X0TypeEnvironment.complete_types_last.
 have Fact := NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types_sound (4231%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite assert2_guard_abstract_type in Fact. exact Fact.
Qed.
Lemma assert3_guard_abstract_type : NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types (5928%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma assert3_canonical_guard_type : TE.vtyp (5928%num) NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types = Fuint 1.
Proof.
 unfold NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types. have Positive := NutProof.X0TypeEnvironment.X0TypeEnvironment.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite NutProof.X0TypeEnvironment.X0TypeEnvironment.complete_types_last.
 have Fact := NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types_sound (5928%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite assert3_guard_abstract_type in Fact. exact Fact.
Qed.
Lemma assert4_guard_abstract_type : NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types (5931%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma assert4_canonical_guard_type : TE.vtyp (5931%num) NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types = Fuint 1.
Proof.
 unfold NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types. have Positive := NutProof.X0TypeEnvironment.X0TypeEnvironment.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite NutProof.X0TypeEnvironment.X0TypeEnvironment.complete_types_last.
 have Fact := NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types_sound (5931%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite assert4_guard_abstract_type in Fact. exact Fact.
Qed.
Lemma assert5_guard_abstract_type : NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types (5933%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma assert5_canonical_guard_type : TE.vtyp (5933%num) NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types = Fuint 1.
Proof.
 unfold NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types. have Positive := NutProof.X0TypeEnvironment.X0TypeEnvironment.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite NutProof.X0TypeEnvironment.X0TypeEnvironment.complete_types_last.
 have Fact := NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types_sound (5933%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite assert5_guard_abstract_type in Fact. exact Fact.
Qed.

End ProtocolGuards.
