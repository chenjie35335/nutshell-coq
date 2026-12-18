From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts X0ConnectionEquations.

From NutFixed Require Import CSRZero.
Module X0Logic.
Export SharedCircuitAliases.ExportCircuit.
Export SharedCircuitAliases.ExportNodes.
Export SharedCircuitAliases.ExportExpression.
Module L := LoFirrtl.
Module X := X0ConnectionEquations.X0ConnectionEquations.
Module Z := CSRZero.CSRZero.

(* The inactive write data can have arbitrary width. A zero word remains
   zero across both extension rules and even a mismatched mux. *)
Definition zero (x:bits) := exists w, x = zeros w.
Lemma extend n x : zero x -> zero (zext n x).
Proof. move=> [k ->]. rewrite zext_zero. by eexists. Qed.
Lemma signed n x : zero x -> zero (sext n x).
Proof. move=> [k ->]. rewrite /sext msb_zeros. exact (extend n (zeros k) (ex_intro _ k Logic.eq_refl)). Qed.
Lemma fitted t x : zero x -> zero (C.fit t x).
Proof.
 move=> [k ->]. case: t => *; try exact (ex_intro _ _ (Z.fit_zero _ _)).
 unfold C.fit. rewrite /sext msb_zeros. exact (ex_intro _ _ (Z.fit_zero _ _)).
Qed.
Section LocalFacts.
Variables (choices : F.invalid_choices) (phase : F.formal_phase) (te : TE.env) (s : Store.t).
Definition at_zero v := zero (Store.acc v s).
Definition eqn v e := N.final_node_equation choices phase [::] te s v e.
Definition ref v := @Eref VarOrder.T v.
Definition mux c x y := @Emux VarOrder.T c (ref x) (ref y).
Definition bit0 := @Econst VarOrder.T (Fuint 1) [::false].
Definition ne v := @Eprim_binop VarOrder.T (Bcomp Bneq) (ref v) bit0.
Definition eq0 v := @Eprim_binop VarOrder.T (Bcomp Beq) bit0 (ref v).
Lemma alias v x : eqn v (ref x) -> at_zero x -> at_zero v.
Proof.
 move=> Eq Val. have [_ A] := Z.node _ _ _ _ _ _ _ Eq Logic.eq_refl.
 rewrite /at_zero A. exact (fitted _ _ Val).
Qed.
Lemma conn v x : X.final_connection_equation choices phase [::] te s v (ref x) ->
 TE.vtyp v te = Fuint 64 -> at_zero x -> Store.acc v s = zeros 64.
Proof.
 move=> [word [E A]] T [k Val]. change (Some (Store.acc x s) = Some word) in E.
 by rewrite A -(Some_inj E) T Val Z.fit_zero.
Qed.
Lemma select_zero c x y :
 (~~ is_zero (C.value c s te) -> at_zero x) ->
 at_zero y -> zero (C.value (mux c x y) s te).
Proof.
 move=> Xv Yv.
 unfold mux, ref, C.value. simpl.
 unfold C.value in Xv. have [vc H] := expression_without_memory_preserves_register_store c Store.empty s te. rewrite H in Xv *. cbn [snd] in Xv |- *.
 case: (TE.vtyp x te); case: (TE.vtyp y te) => *; try by exists 0.
 - case On: (~~ _) ; apply extend; [exact (Xv On)|exact Yv].
 - case On: (~~ _) ; apply signed; [exact (Xv On)|exact Yv].
Qed.
Lemma both v c x y : eqn v (mux (ref c) x y) ->
 at_zero x -> at_zero y -> at_zero v.
Proof.
 move=> Eq A B. have [_ E] := Z.node _ _ _ _ _ _ _ Eq Logic.eq_refl.
 rewrite /at_zero E. apply fitted. exact (select_zero _ _ _ (fun _ => A) B).
Qed.
Lemma disjoint d g : eqn g (ne d) -> ~~ is_zero (Store.acc g s) ->
 ~~ is_zero (C.value (eq0 d) s te) -> False.
Proof.
 move=> Eq. have [_ E] := Z.node _ _ _ _ _ _ _ Eq Logic.eq_refl.
 rewrite E /ne /eq0 /ref /bit0 !value_binary.
 cbn [L.type_of_fexpr]. case: (TE.vtyp d te) => [w|w|w|w| | | | ] A B; try discriminate.
 cbn [L.ebinop_op L.binop_bcmp] in A,B. 
 rewrite eq_sym maxnC in B. move: A B. case: (_ == _) => //.
Qed.
Lemma guarded v g d mid x y :
 eqn v (mux (ref g) mid y) -> eqn g (ne d) -> eqn mid (mux (eq0 d) x y) ->
 at_zero y -> at_zero v.
Proof.
 move=> V G M Y. have [_ E] := Z.node _ _ _ _ _ _ _ V Logic.eq_refl.
 rewrite /at_zero E. apply fitted. apply select_zero; last exact Y.
 move=> On. have [_ A] := Z.node _ _ _ _ _ _ _ M Logic.eq_refl.
 rewrite /at_zero A. apply fitted. apply select_zero; last exact Y.
 move=> Inner. exact (False_rect _ (disjoint _ _ G On Inner)).
Qed.
End LocalFacts.
End X0Logic.
