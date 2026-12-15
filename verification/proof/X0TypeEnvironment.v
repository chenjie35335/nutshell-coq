From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoVerification LoFormalNodeEquations.
From NutProof Require Import NutCoreModel X0ConnectionEquations.
Module X0TypeEnvironment.




Definition static_expression_type (body:fexpr VarOrder.T) : option fgtyp :=
 match body with Econst typ _ => Some typ | Eprim_binop (Bcomp _) _ _ => Some (Fuint 1) | _ => None end.
Lemma static_expression_type_sound body typ : static_expression_type body = Some typ -> forall te, firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te = typ.
Proof. destruct body; cbn [static_expression_type]; try discriminate.
 - by move=> [= <-].
 - match goal with op : ebinop |- _ => destruct op end; try discriminate. by move=> [= <-].
Qed.
Fixpoint abstract_node_types identifier ss tracked :=
 match ss with [::] => tracked | st::rest => abstract_node_types identifier rest
 (match st with Snode sink body => if identifier == sink then static_expression_type body else tracked | _ => tracked end) end.
Definition tracks identifier (tracked:option fgtyp) te : Prop := match tracked with Some typ => TE.vtyp identifier te = typ | None => True end.
Lemma abstract_node_types_sound identifier ss : forall tracked te,
 tracks identifier tracked te -> tracks identifier (abstract_node_types identifier ss tracked) (firrtl.LoVerification.LoVerification.node_types ss te).
Proof.
 elim: ss => [|st rest IH] tracked te Tracked; first exact Tracked.
 change (tracks identifier (abstract_node_types identifier rest (match st with Snode sink body => if identifier == sink then static_expression_type body else tracked | _ => tracked end))
 (firrtl.LoVerification.LoVerification.node_types rest (match st with Snode sink body => TE.add sink (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te) te | _ => te end))).
 apply IH. destruct st as [|wid wt|reg|mem|inst|sink body|sink body|sink|cond yes no|clk en ret]; try exact Tracked.
 case Same: (identifier == sink).
 - destruct (static_expression_type body) as [typ|] eqn:Static; last exact I.
   unfold tracks. rewrite (TE.vtyp_add_eq Same). exact (static_expression_type_sound _ _ Static te).
 - destruct tracked as [typ|]; last exact I. unfold tracks in *. have Different : identifier != sink by rewrite Same. rewrite (TE.vtyp_add_neq Different). exact Tracked.
Qed.
Definition x0_runtime_wires : seq (VarOrder.T * fgtyp) :=
 [::(8209%num,Fuint 64);(7846%num,Fuint 64);(8600%num,Fuint 64);(8900%num,Fuint 1);
 (9772%num,Fuint 1);(9914%num,Fuint 64);(9116%num,Fuint 64);(9764%num,Fuint 64)].
Definition wire_initial_check (kv:VarOrder.T*fgtyp) := TE.vtyp kv.1 (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == kv.2.
Lemma x0_runtime_initial_types : all wire_initial_check x0_runtime_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma all_filter_preserve (A:Type) (P Q:A->bool) ss : all P ss -> all P (filter Q ss).
Proof. elim: ss => [|head tail IH] //=. move/andP=> [Head Tail]. case: (Q head); cbn; last exact (IH Tail). by rewrite Head (IH Tail). Qed.
Lemma x0_runtime_outside_nodes_full :
 all (fun kv => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) x0_runtime_wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma all_implication (A:Type) (P Q:A->bool) ss :
 (forall x, P x -> Q x) -> all P ss -> all Q ss.
Proof. move=> Imp. elim: ss => [|head tail IH] //=. move/andP=>[Head Tail]. by rewrite (Imp _ Head) (IH Tail). Qed.
Lemma x0_runtime_outside_nodes : all (fun kv => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts)) x0_runtime_wires = true.
Proof.
 apply (all_implication _ (fun kv => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts)); last exact x0_runtime_outside_nodes_full.
 move=> kv Full. unfold firrtl.LoCircuit.LoCircuit.pending. apply all_filter_preserve. exact Full.
Qed.
Lemma x0_guard_abstract_type : abstract_node_types (8771%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma x0_commit_outside_nodes : all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside (8603%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma x0_commit_initial_type : TE.vtyp (8603%num) (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) = Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma node_types_frame identifier ss : all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside identifier) ss -> forall te,
 TE.vtyp identifier (firrtl.LoVerification.LoVerification.node_types ss te) = TE.vtyp identifier te.
Proof.
 elim: ss => [|st rest IH] /=; first by [].
 move/andP => [Head Tail] te.
 change (TE.vtyp identifier (firrtl.LoVerification.LoVerification.node_types rest (match st with Snode sink body => TE.add sink (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te) te | _ => te end)) = TE.vtyp identifier te).
 rewrite (IH Tail). destruct st; try reflexivity. exact (TE.vtyp_add_neq Head).
Qed.
Lemma complete_types_last n ss : forall te, firrtl.LoVerification.LoVerification.complete_types n.+1 ss te = firrtl.LoVerification.LoVerification.node_types ss (firrtl.LoVerification.LoVerification.complete_types n ss te).
Proof. elim: n => [|n IH] te; [reflexivity|]. simpl. exact (IH (firrtl.LoVerification.LoVerification.node_types ss te)). Qed.
Lemma complete_types_frame identifier ss : all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside identifier) ss -> forall n te,
 TE.vtyp identifier (firrtl.LoVerification.LoVerification.complete_types n ss te) = TE.vtyp identifier te.
Proof. move=> Outside. elim=> [|n IH] te; first reflexivity.
 rewrite complete_types_last (node_types_frame identifier ss Outside). exact (IH te). Qed.
Definition canonical_types := firrtl.LoVerification.LoVerification.complete_types (size lo_module_0_stmts) lo_module_0_stmts (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts).
Lemma x0_canonical_commit_type : TE.vtyp (8603%num) canonical_types = Fuint 1.
Proof. unfold canonical_types. rewrite (complete_types_frame _ _ x0_commit_outside_nodes). exact x0_commit_initial_type. Qed.
Lemma x0_stmts_nonempty : 0 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts.
Lemma x0_canonical_guard_type : TE.vtyp (8771%num) canonical_types = Fuint 1.
Proof.
 unfold canonical_types. have Positive := x0_stmts_nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite complete_types_last.
 have Fact := abstract_node_types_sound (8771%num) lo_module_0_stmts None
 (firrtl.LoVerification.LoVerification.complete_types n lo_module_0_stmts (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite x0_guard_abstract_type in Fact. exact Fact.
Qed.
Print Assumptions x0_canonical_guard_type.
Print Assumptions x0_canonical_commit_type.
End X0TypeEnvironment.
