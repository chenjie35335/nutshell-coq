From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoVerification.
From NutProof Require Import NutCoreModel LSUTypeEnvironment ActualTLBRegisterProjection.
Module P2C := LoCircuit.LoCircuit.
Module P2V := LoVerification.LoVerification.
Lemma tlb2_register_initial_type :
 TE.vtyp (4227%num) (P2C.type_env lo_module_0_ports lo_module_0_stmts) = Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb2_register_not_node : all (type_node_outside (4227%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Definition tlb2_gate_prefix := take 59915 lo_module_0_stmts.
Definition tlb2_gate_suffix := drop 59916 lo_module_0_stmts.
Lemma tlb2_gate_bound : 59915 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb2_gate_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 59915 = lo_module_0_stmt_59915.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb2_gate_split : lo_module_0_stmts = tlb2_gate_prefix ++ lo_module_0_stmt_59915 :: tlb2_gate_suffix.
Proof.
 have Split := tlb_sequence_split_at (@Sskip VarOrder.T) lo_module_0_stmts 59915 tlb2_gate_bound.
 rewrite tlb2_gate_nth in Split. exact Split.
Qed.
Lemma tlb2_gate_suffix_outside : all (type_node_outside (4231%num)) tlb2_gate_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb2_stmts_nonempty : 0 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma tlb2_gate_comparison_suffix a b suffix te :
 all (type_node_outside (4231%num)) suffix = true ->
 TE.vtyp (4231%num) (P2V.node_types
 (@Snode VarOrder.T (4231%num) (@Eprim_binop VarOrder.T (Bcomp Beq) a b) :: suffix) te) = Fuint 1.
Proof.
 move=> Outside.
 change (TE.vtyp (4231%num) (P2V.node_types suffix (TE.add (4231%num) (Fuint 1) te)) = Fuint 1).
 rewrite (node_types_frame (4231%num) suffix Outside).
 exact (TE.vtyp_add_eq (eqxx (4231%num))).
Qed.
Local Opaque lo_module_0_stmts tlb2_gate_prefix tlb2_gate_suffix.
Lemma tlb2_gate_one_pass te : TE.vtyp (4231%num) (P2V.node_types lo_module_0_stmts te) = Fuint 1.
Proof.
 rewrite tlb2_gate_split node_types_append.
 apply tlb2_gate_comparison_suffix. exact tlb2_gate_suffix_outside.
Qed.
Lemma tlb2_complete_types_frame identifier statements :
 all (type_node_outside identifier) statements = true ->
 forall n te, TE.vtyp identifier (P2V.complete_types n statements te) = TE.vtyp identifier te.
Proof.
 move=> Outside. elim=> [|n IH] te; [reflexivity|].
 cbn [P2V.complete_types]. rewrite IH. exact (node_types_frame identifier statements Outside te).
Qed.
Lemma tlb2_register_complete_frame n te :
 TE.vtyp (4227%num) (P2V.complete_types n lo_module_0_stmts te) = TE.vtyp (4227%num) te.
Proof. exact (tlb2_complete_types_frame (4227%num) lo_module_0_stmts tlb2_register_not_node n te). Qed.
Definition tlb2_canonical_types := P2V.complete_types (size lo_module_0_stmts)
 lo_module_0_stmts (P2C.type_env lo_module_0_ports lo_module_0_stmts).
Theorem tlb2_canonical_register_type : TE.vtyp (4227%num) tlb2_canonical_types = Fuint 1.
Proof. unfold tlb2_canonical_types. rewrite tlb2_register_complete_frame. exact tlb2_register_initial_type. Qed.
Theorem tlb2_canonical_gate_type : TE.vtyp (4231%num) tlb2_canonical_types = Fuint 1.
Proof.
 unfold tlb2_canonical_types.
 destruct (size lo_module_0_stmts) as [|n] eqn:Size.
 - pose proof tlb2_stmts_nonempty as Nonempty. rewrite Size in Nonempty. discriminate Nonempty.
 - rewrite complete_types_last_iteration. apply tlb2_gate_one_pass.
Qed.
Print Assumptions tlb2_canonical_register_type.
Print Assumptions tlb2_canonical_gate_type.
