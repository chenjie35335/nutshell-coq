From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From firrtl Require Import LoFormalVerification LoVerification.
From NutProof Require Import NutCoreModel X0TypeEnvironment.
Module ProtocolCanonical.




Lemma assert0_predicate_abstract_type : NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types (4225%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma assert0_canonical_predicate_type : TE.vtyp (4225%num) NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types = Fuint 1.
Proof.
 unfold NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types. have Positive := NutProof.X0TypeEnvironment.X0TypeEnvironment.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite NutProof.X0TypeEnvironment.X0TypeEnvironment.complete_types_last.
 have Fact := NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types_sound (4225%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite assert0_predicate_abstract_type in Fact. exact Fact.
Qed.
Lemma assert1_predicate_abstract_type : NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types (4228%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma assert1_canonical_predicate_type : TE.vtyp (4228%num) NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types = Fuint 1.
Proof.
 unfold NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types. have Positive := NutProof.X0TypeEnvironment.X0TypeEnvironment.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite NutProof.X0TypeEnvironment.X0TypeEnvironment.complete_types_last.
 have Fact := NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types_sound (4228%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite assert1_predicate_abstract_type in Fact. exact Fact.
Qed.
Lemma assert2_predicate_abstract_type : NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types (4230%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma assert2_canonical_predicate_type : TE.vtyp (4230%num) NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types = Fuint 1.
Proof.
 unfold NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types. have Positive := NutProof.X0TypeEnvironment.X0TypeEnvironment.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite NutProof.X0TypeEnvironment.X0TypeEnvironment.complete_types_last.
 have Fact := NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types_sound (4230%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite assert2_predicate_abstract_type in Fact. exact Fact.
Qed.
Lemma assert3_predicate_abstract_type : NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types (5927%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma assert3_canonical_predicate_type : TE.vtyp (5927%num) NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types = Fuint 1.
Proof.
 unfold NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types. have Positive := NutProof.X0TypeEnvironment.X0TypeEnvironment.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite NutProof.X0TypeEnvironment.X0TypeEnvironment.complete_types_last.
 have Fact := NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types_sound (5927%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite assert3_predicate_abstract_type in Fact. exact Fact.
Qed.
Lemma assert4_predicate_abstract_type : NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types (5930%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma assert4_canonical_predicate_type : TE.vtyp (5930%num) NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types = Fuint 1.
Proof.
 unfold NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types. have Positive := NutProof.X0TypeEnvironment.X0TypeEnvironment.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite NutProof.X0TypeEnvironment.X0TypeEnvironment.complete_types_last.
 have Fact := NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types_sound (5930%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite assert4_predicate_abstract_type in Fact. exact Fact.
Qed.
Lemma assert5_predicate_abstract_type : NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types (5932%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma assert5_canonical_predicate_type : TE.vtyp (5932%num) NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types = Fuint 1.
Proof.
 unfold NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types. have Positive := NutProof.X0TypeEnvironment.X0TypeEnvironment.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite NutProof.X0TypeEnvironment.X0TypeEnvironment.complete_types_last.
 have Fact := NutProof.X0TypeEnvironment.X0TypeEnvironment.abstract_node_types_sound (5932%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite assert5_predicate_abstract_type in Fact. exact Fact.
Qed.
End ProtocolCanonical.
