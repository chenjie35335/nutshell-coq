From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
Module FixedCSRCommon.
Export SharedCircuitAliases.ExportCircuit.
Export SharedCircuitAliases.ExportNodes.
Export SharedCircuitAliases.ExportExpression.
Module L := LoFirrtl.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Inductive form := RW|RS|RC|RWI|RSI|RCI.
Definition select positions := map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions.
Lemma nth_list_member (A:Type) (fallback:A) ss index : index < size ss -> List.In (nth fallback ss index) ss.
Proof. elim: ss index => [|head tail IH] [|index] //= Bound; first by left.
 right. apply IH. exact Bound. Qed.
Lemma selected_nth_member {A : Type} (default : A) xs indices :
 (forall i, List.In i indices -> (i < size xs)%nat) ->
 forall x, List.In x (map (nth default xs) indices) -> List.In x xs.
Proof.
 intros Bounds x Member. apply List.in_map_iff in Member as [i [Equal Member]].
 subst x. exact (nth_list_member _ _ _ _ (Bounds i Member)).
Qed.
Definition run_binop op w1 w2 a b :=
 LoCircuit.LoCircuit.fit (LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T op (@Econst VarOrder.T (Fuint w1) [::]) (@Econst VarOrder.T (Fuint w2) [::])) (TE.empty _))
   (LoFirrtl.ebinop_op op (Fuint w1) (Fuint w2) a b).
Definition literal w x := zext (w - size x) x.
Section Facts.
Variables (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (phase:LoFormalExpr.LoFormalExpr.formal_phase) (te:TE.env) (s:Store.t).
Local Notation node := ( LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s).
Lemma rhs v x w width bits op :
 node v (@Eprim_binop VarOrder.T op (Eref x) (@Econst VarOrder.T (Fuint width) bits)) ->
 TE.vtyp x te = Fuint w ->
 Store.acc v s = run_binop op w width (Store.acc x s) (literal width bits).
Proof.
 move=> E T. have [_ V] := node_legacy _ _ _ _ _ _ _ E Logic.eq_refl.
 rewrite value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. destruct op; cbn [LoFirrtl.type_of_fexpr] in V; rewrite ?T in V; exact V.
Qed.
Lemma slice v x hi lo :
 node v (@Eprim_unop VarOrder.T (Uextr hi lo) (Eref x)) ->
 Store.acc v s = extract hi lo (Store.acc x s).
Proof.
 move=> [_ [y [E Z]]]. change (Some (extract hi lo (Store.acc x s)) = Some y) in E.
 injection E as H. subst y.
 change (Store.acc v s = C.fit (Fuint (hi-lo+1)) (extract hi lo (Store.acc x s))) in Z.
 rewrite Z fit_uint_low. have H:=low_size (extract hi lo (Store.acc x s)).
 by rewrite size_extract in H.
Qed.
Lemma pair v x y w op :
 node v (@Eprim_binop VarOrder.T op (Eref x) (Eref y)) ->
 TE.vtyp x te = Fuint w -> TE.vtyp y te = Fuint w ->
 Store.acc v s = run_binop op w w (Store.acc x s) (Store.acc y s).
Proof.
 move=> E Tx Ty. have [_ V] := node_legacy _ _ _ _ _ _ _ E Logic.eq_refl.
 rewrite value_binary in V. destruct op; cbn [L.type_of_fexpr] in V; rewrite ?Tx ?Ty in V; exact V.
Qed.
End Facts.
End FixedCSRCommon.
