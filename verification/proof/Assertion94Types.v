From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From firrtl Require Import LoFormalVerification LoVerification.
From NutProof Require Import NutCoreModel X0TypeEnvironment.
Module Assertion94Types.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module P := LoFormalVerification.LoFormalVerification.
Module T := X0TypeEnvironment.X0TypeEnvironment.
Lemma assert94_predicate_abstract_type : T.abstract_node_types (8809%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma assert94_canonical_predicate_type : TE.vtyp (8809%num) T.canonical_types = Fuint 1.
Proof.
 unfold T.canonical_types. have Positive := T.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite T.complete_types_last.
 have Fact := T.abstract_node_types_sound (8809%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (C.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite assert94_predicate_abstract_type in Fact. exact Fact.
Qed.
Print Assumptions assert94_canonical_predicate_type.
End Assertion94Types.
