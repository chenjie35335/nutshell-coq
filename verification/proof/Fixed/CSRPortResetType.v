From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CSRIdPredicates.
Module CSRPortResetType.
Module V:=LoVerification.LoVerification.
Export SharedCircuitAliases.ExportCircuit.
Module X:=X0ConnectionEquations.X0ConnectionEquations.
Import CSRIdPredicates.CSRIdPredicates.
Definition before := take 91716 lo_module_0_stmts.
Definition after := drop 91717 lo_module_0_stmts.
Lemma where_commit : lo_module_0_stmts = before ++ lo_module_0_stmt_91716 :: after.
Proof.
 have B : 91716 < size lo_module_0_stmts by vm_compute.
 have T : nth (@Sskip VarOrder.T) lo_module_0_stmts 91716 = lo_module_0_stmt_91716 by vm_compute.
 rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ B) T. reflexivity.
Qed.
Lemma source : TE.vtyp (9943%num) (C.type_env lo_module_0_ports lo_module_0_stmts) = Fuint 1.
Proof. vm_compute. reflexivity. Qed.
Lemma frames :
 all (X.type_node_outside (9943%num)) lo_module_0_stmts /\
 all (X.type_node_outside (9943%num)) before /\
 all (X.type_node_outside (9959%num)) after.
Proof. vm_compute. repeat split; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.type_env TE.vtyp before after.
Lemma frame id ss : all (X.type_node_outside id) ss ->
 forall te, TE.vtyp id (V.node_types ss te) = TE.vtyp id te.
Proof.
 elim: ss => [|st tail IH]; first reflexivity.
 move=> /andP [Head Rest] te.
 change (TE.vtyp id (V.node_types tail (match st with Snode v body =>
     TE.add v (LoFirrtl.type_of_fexpr body te) te | _ => te end)) = TE.vtyp id te).
 rewrite (IH Rest). destruct st; try reflexivity. exact (TE.vtyp_add_neq Head).
Qed.
Lemma prior n :
 TE.vtyp (9943%num) (V.complete_types n lo_module_0_stmts
 (C.type_env lo_module_0_ports lo_module_0_stmts)) = Fuint 1.
Proof.
 elim: n => [|n IH]; first exact source.
 by rewrite complete_types_last (frame _ _ (proj1 frames)).
Qed.
Lemma append_types xs ys te : V.node_types (xs ++ ys) te = V.node_types ys (V.node_types xs te).
Proof.
 elim: xs te => [|st xs IH] te; first reflexivity.
 exact (IH (match st with Snode v body => TE.add v (LoFirrtl.type_of_fexpr body te) te | _ => te end)).
Qed.
Lemma step_types id e xs te :
 V.node_types ((@Snode VarOrder.T id e)::xs) te =
 V.node_types xs (TE.add id (LoFirrtl.type_of_fexpr e te) te).
Proof. reflexivity. Qed.
Lemma commit_step te :
 TE.vtyp (9943%num) te = Fuint 1 ->
 TE.vtyp (9959%num) (V.node_types lo_module_0_stmts te) = Fuint 1.
Proof.
 move=> H. rewrite where_commit append_types.
 rewrite /lo_module_0_stmt_91716 step_types.
 rewrite (frame _ _ (proj2 (proj2 frames))) (TE.vtyp_add_eq (eqxx _)).
 cbn [LoFirrtl.type_of_fexpr]. by rewrite (frame _ _ (proj1 (proj2 frames))) H.
Qed.
Lemma commit_type : TE.vtyp (9959%num) canonical_types = Fuint 1.
Proof.
 unfold canonical_types. have Positive := nonempty.
 destruct (size lo_module_0_stmts) as [|n] eqn:Count; first discriminate.
 rewrite complete_types_last. exact (commit_step _ (prior n)).
Qed.
Print Assumptions commit_type.
End CSRPortResetType.
