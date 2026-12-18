From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution.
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
Lemma x0_stmts_nonempty : 0 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
End X0TypeEnvironment.

