From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
Module DUTFrontendAssumeCanonicalTypes.
Definition nodes : seq VarOrder.T := [::(46225%num)].
Lemma abstract_types : all (fun identifier=>OX_T.abstract_node_types identifier lo_module_0_stmts None == Some (Fuint 1)) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_initial : TE.vtyp (46226%num) (OX_C.type_env lo_module_0_ports lo_module_0_stmts)=Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_frame : all (OX_X.type_node_outside (46226%num)) lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts.
Lemma canonical_valid : TE.vtyp (46226%num) OX_T.canonical_types=Fuint 1.
Proof. unfold OX_T.canonical_types. rewrite (OX_T.complete_types_frame _ _ valid_frame). exact valid_initial. Qed.
Lemma canonical_node identifier : List.In identifier nodes -> TE.vtyp identifier OX_T.canonical_types=Fuint 1.
Proof.
 move=> Member.
 have /eqP Abstract:=OX_N.all_list_member _ _ _ _ abstract_types Member.
 unfold OX_T.canonical_types. have Positive:=OX_T.x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite OX_T.complete_types_last.
 have Fact:=OX_T.abstract_node_types_sound identifier lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts (OX_C.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite Abstract in Fact. exact Fact.
Qed.
Print Assumptions canonical_valid.
Print Assumptions canonical_node.
End DUTFrontendAssumeCanonicalTypes.
