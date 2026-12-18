From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoVerification LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRootInstances.
From NutFixed Require Import UpdatedStatic.
Module CSRIdPredicates.
(* Reuse the constant-type projection from X0TypeEnvironment for the
   new comparison nodes, regardless of how many type passes are run. *)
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
Lemma complete_types_last n ss : forall te, firrtl.LoVerification.LoVerification.complete_types n.+1 ss te = firrtl.LoVerification.LoVerification.node_types ss (firrtl.LoVerification.LoVerification.complete_types n ss te).
Proof. elim: n => [|n IH] te; [reflexivity|]. simpl. exact (IH (firrtl.LoVerification.LoVerification.node_types ss te)). Qed.

Definition canonical_types := firrtl.LoVerification.LoVerification.complete_types
 (size lo_module_0_stmts) lo_module_0_stmts
 (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts).
Lemma nonempty : 0 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma type_10016 : abstract_node_types (10016%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma type_10018 : abstract_node_types (10018%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma type_10020 : abstract_node_types (10020%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma type_10022 : abstract_node_types (10022%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts.
Lemma bit_type v : abstract_node_types v lo_module_0_stmts None = Some (Fuint 1) ->
 TE.vtyp v canonical_types = Fuint 1.
Proof.
 move=> H. unfold canonical_types. have Positive := nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite complete_types_last.
 have Fact := abstract_node_types_sound v lo_module_0_stmts None
 (LoVerification.LoVerification.complete_types n lo_module_0_stmts
 (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)) I.
 rewrite H in Fact. exact Fact.
Qed.
End CSRIdPredicates.
