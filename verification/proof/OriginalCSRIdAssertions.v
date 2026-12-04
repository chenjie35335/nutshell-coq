From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From firrtl Require Import LoFormalVerification LoVerification.
From NutProof Require Import NutCoreModel CSRIdHistory OriginalX0Assertion X0TypeEnvironment LoRootInstances.
From NutProof Require Import CSRIdAssertion40 CSRIdAssertion41 CSRIdAssertion42 CSRIdAssertion43.
Module OriginalCSRIdAssertions.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module P := LoFormalVerification.LoFormalVerification.
Module T := X0TypeEnvironment.X0TypeEnvironment.
Definition assert40_predicate_abstract_type := CSRIdAssertion40.CSRIdAssertion40.assert40_predicate_abstract_type.
Definition assert40_canonical_predicate_type := CSRIdAssertion40.CSRIdAssertion40.assert40_canonical_predicate_type.
Definition nutcore_assert40 := CSRIdAssertion40.CSRIdAssertion40.nutcore_assert40.
Definition assert41_predicate_abstract_type := CSRIdAssertion41.CSRIdAssertion41.assert41_predicate_abstract_type.
Definition assert41_canonical_predicate_type := CSRIdAssertion41.CSRIdAssertion41.assert41_canonical_predicate_type.
Definition nutcore_assert41 := CSRIdAssertion41.CSRIdAssertion41.nutcore_assert41.
Definition assert42_predicate_abstract_type := CSRIdAssertion42.CSRIdAssertion42.assert42_predicate_abstract_type.
Definition assert42_canonical_predicate_type := CSRIdAssertion42.CSRIdAssertion42.assert42_canonical_predicate_type.
Definition nutcore_assert42 := CSRIdAssertion42.CSRIdAssertion42.nutcore_assert42.
Definition assert43_predicate_abstract_type := CSRIdAssertion43.CSRIdAssertion43.assert43_predicate_abstract_type.
Definition assert43_canonical_predicate_type := CSRIdAssertion43.CSRIdAssertion43.assert43_canonical_predicate_type.
Definition nutcore_assert43 := CSRIdAssertion43.CSRIdAssertion43.nutcore_assert43.
End OriginalCSRIdAssertions.
