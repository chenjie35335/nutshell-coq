From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations LoFormalVerification LoVerification.
From NutProof Require Import NutCoreModel X0TypeEnvironment.
Module CSRDuplicateTypes.
Module C := LoCircuit.LoCircuit.
Module T := X0TypeEnvironment.X0TypeEnvironment.
Lemma abstract_8658 : T.abstract_node_types (8658%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma canonical_8658 : TE.vtyp (8658%num) T.canonical_types = Fuint 1.
Proof.
 unfold T.canonical_types. have Positive := T.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite T.complete_types_last.
 have Fact := T.abstract_node_types_sound (8658%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (C.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite abstract_8658 in Fact. exact Fact.
Qed.
Print Assumptions canonical_8658.
Lemma abstract_8659 : T.abstract_node_types (8659%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma canonical_8659 : TE.vtyp (8659%num) T.canonical_types = Fuint 1.
Proof.
 unfold T.canonical_types. have Positive := T.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite T.complete_types_last.
 have Fact := T.abstract_node_types_sound (8659%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (C.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite abstract_8659 in Fact. exact Fact.
Qed.
Print Assumptions canonical_8659.
Lemma abstract_8660 : T.abstract_node_types (8660%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma canonical_8660 : TE.vtyp (8660%num) T.canonical_types = Fuint 1.
Proof.
 unfold T.canonical_types. have Positive := T.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite T.complete_types_last.
 have Fact := T.abstract_node_types_sound (8660%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (C.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite abstract_8660 in Fact. exact Fact.
Qed.
Print Assumptions canonical_8660.
Lemma abstract_8661 : T.abstract_node_types (8661%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma canonical_8661 : TE.vtyp (8661%num) T.canonical_types = Fuint 1.
Proof.
 unfold T.canonical_types. have Positive := T.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite T.complete_types_last.
 have Fact := T.abstract_node_types_sound (8661%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (C.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite abstract_8661 in Fact. exact Fact.
Qed.
Print Assumptions canonical_8661.
Lemma abstract_8662 : T.abstract_node_types (8662%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma canonical_8662 : TE.vtyp (8662%num) T.canonical_types = Fuint 1.
Proof.
 unfold T.canonical_types. have Positive := T.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite T.complete_types_last.
 have Fact := T.abstract_node_types_sound (8662%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (C.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite abstract_8662 in Fact. exact Fact.
Qed.
Print Assumptions canonical_8662.
Lemma abstract_8663 : T.abstract_node_types (8663%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma canonical_8663 : TE.vtyp (8663%num) T.canonical_types = Fuint 1.
Proof.
 unfold T.canonical_types. have Positive := T.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite T.complete_types_last.
 have Fact := T.abstract_node_types_sound (8663%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (C.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite abstract_8663 in Fact. exact Fact.
Qed.
Print Assumptions canonical_8663.
Lemma abstract_8684 : T.abstract_node_types (8684%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma canonical_8684 : TE.vtyp (8684%num) T.canonical_types = Fuint 1.
Proof.
 unfold T.canonical_types. have Positive := T.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite T.complete_types_last.
 have Fact := T.abstract_node_types_sound (8684%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (C.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite abstract_8684 in Fact. exact Fact.
Qed.
Print Assumptions canonical_8684.
Lemma abstract_8685 : T.abstract_node_types (8685%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma canonical_8685 : TE.vtyp (8685%num) T.canonical_types = Fuint 1.
Proof.
 unfold T.canonical_types. have Positive := T.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite T.complete_types_last.
 have Fact := T.abstract_node_types_sound (8685%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (C.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite abstract_8685 in Fact. exact Fact.
Qed.
Print Assumptions canonical_8685.
Lemma abstract_8686 : T.abstract_node_types (8686%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma canonical_8686 : TE.vtyp (8686%num) T.canonical_types = Fuint 1.
Proof.
 unfold T.canonical_types. have Positive := T.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite T.complete_types_last.
 have Fact := T.abstract_node_types_sound (8686%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (C.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite abstract_8686 in Fact. exact Fact.
Qed.
Print Assumptions canonical_8686.
Lemma abstract_8687 : T.abstract_node_types (8687%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma canonical_8687 : TE.vtyp (8687%num) T.canonical_types = Fuint 1.
Proof.
 unfold T.canonical_types. have Positive := T.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite T.complete_types_last.
 have Fact := T.abstract_node_types_sound (8687%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (C.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite abstract_8687 in Fact. exact Fact.
Qed.
Print Assumptions canonical_8687.
Lemma abstract_8694 : T.abstract_node_types (8694%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma canonical_8694 : TE.vtyp (8694%num) T.canonical_types = Fuint 1.
Proof.
 unfold T.canonical_types. have Positive := T.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite T.complete_types_last.
 have Fact := T.abstract_node_types_sound (8694%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (C.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite abstract_8694 in Fact. exact Fact.
Qed.
Print Assumptions canonical_8694.
Lemma abstract_8695 : T.abstract_node_types (8695%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma canonical_8695 : TE.vtyp (8695%num) T.canonical_types = Fuint 1.
Proof.
 unfold T.canonical_types. have Positive := T.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite T.complete_types_last.
 have Fact := T.abstract_node_types_sound (8695%num) lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (C.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite abstract_8695 in Fact. exact Fact.
Qed.
Print Assumptions canonical_8695.
End CSRDuplicateTypes.
