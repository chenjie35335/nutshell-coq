From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts.
From NutUpdated Require Import CSRZero X0Logic.
Module MemoryLane.
Import X0Logic.X0Logic.
Record lane := Lane {
 out_id : VarOrder.T; decoded : VarOrder.T; allowed : VarOrder.T;
 exc : VarOrder.T; combined : VarOrder.T; walking : VarOrder.T;
 walk_fault : VarOrder.T; misaligned : VarOrder.T;
 walk_ok : VarOrder.T; aligned : VarOrder.T
}.
Definition bit1 := @Econst VarOrder.T (Fuint 1) [::true].
Definition invbit v := @Eprim_binop VarOrder.T (Bcomp Beq) (ref v) bit0.
Definition node v e := @Snode VarOrder.T v e.
Definition head_id (ls:seq lane) fallback :=
 match ls with [::] => fallback | r::_ => out_id r end.
Definition branch r tail := [::
 node (out_id r) (mux (ref (decoded r)) (allowed r) tail);
 node (allowed r) (invbit (exc r));
 node (exc r) (ref (combined r));
 node (combined r) (mux (ref (walking r)) (walk_fault r) (misaligned r));
 node (walk_fault r) (@Emux VarOrder.T (ref (walk_ok r)) (ref (misaligned r)) bit1);
 node (misaligned r) (invbit (aligned r))].
Fixpoint tree ls fallback :=
 match ls with
 | [::] => [::node fallback bit0]
 | r::tl => branch r (head_id tl fallback) ++ tree tl fallback
 end.
Definition fault s r :=
 Store.acc (aligned r) s = [::false] \/
 (~~ is_zero (Store.acc (walking r) s)) /\ is_zero (Store.acc (walk_ok r) s).
Definition blocked s ls := forall r, List.In r ls ->
 ~~ is_zero (Store.acc (decoded r) s) -> fault s r.
Section LocalFacts.
Variables (choices:F.invalid_choices) (phase:F.formal_phase) (te:TE.env) (s:Store.t).
Definition bit v b := TE.vtyp v te = Fuint 1 /\ Store.acc v s = [::b].
Lemma invert v x b : eqn choices phase te s v (invbit x) ->
 bit x b -> bit v (~~ b).
Proof.
 move=> E [T A]. have [_ V] := Z.node _ _ _ _ _ _ _ E Logic.eq_refl.
 split; first exact (proj1 E).
 unfold invbit, ref, bit0 in V. rewrite value_binary in V.
 cbn [L.type_of_fexpr] in V.
 change (C.value (@Eref VarOrder.T x) s te) with (Store.acc x s) in V.
 rewrite T A in V. by destruct b.
Qed.
Lemma walk_result v ok x :
 eqn choices phase te s v (@Emux VarOrder.T (ref ok) (ref x) bit1) ->
 TE.vtyp x te = Fuint 1 ->
 TE.vtyp v te = Fuint 1 /\
 (Store.acc x s = [::true] \/ is_zero (Store.acc ok s) -> Store.acc v s = [::true]).
Proof.
 move=> E T. have [Ty V] := Z.node _ _ _ _ _ _ _ E Logic.eq_refl.
 unfold ref,bit1 in Ty,V. cbn [L.type_of_fexpr] in Ty. rewrite T in Ty.
 split; first exact Ty.
 rewrite V. unfold C.value. simpl. rewrite T.
 move=> [A|H]; [rewrite A; case: (is_zero _)|rewrite H]; reflexivity.
Qed.
Lemma fault_result v walk a b :
 eqn choices phase te s v (mux (ref walk) a b) ->
 TE.vtyp a te = Fuint 1 -> TE.vtyp b te = Fuint 1 ->
 Store.acc a s = [::true] ->
 (Store.acc b s = [::true] \/ ~~ is_zero (Store.acc walk s)) -> bit v true.
Proof.
 move=> E Ta Tb A B. have [Ty V] := Z.node _ _ _ _ _ _ _ E Logic.eq_refl.
 unfold mux,ref in Ty,V. cbn [L.type_of_fexpr] in Ty. rewrite Ta Tb in Ty.
 split; first exact Ty.
 rewrite V. unfold C.value. simpl. rewrite Ta Tb A.
 case On: (is_zero (Store.acc walk s)); last reflexivity.
 destruct B as [B|B]; [by rewrite B|by rewrite On in B].
Qed.
Lemma lane_zero r tail :
 (forall v e, List.In (node v e) (branch r tail) -> eqn choices phase te s v e) ->
 TE.vtyp (aligned r) te = Fuint 1 ->
 (~~ is_zero (Store.acc (decoded r) s) -> fault s r) ->
 at_zero s tail -> at_zero s (out_id r).
Proof.
 move=> E T Block Rest.
 have [_ V] := Z.node _ _ _ _ _ _ _ (E _ _ ltac:(by left)) Logic.eq_refl.
 rewrite /at_zero V. apply fitted. apply select_zero; last exact Rest.
 move=> On. have Bad := Block On.
 have Mis := E _ _ ltac:(do 5 right; by left).
 have [Tw W] := walk_result _ _ _ (E _ _ ltac:(do 4 right; by left)) (proj1 Mis).
 have H : Store.acc (misaligned r) s = [::true] \/
   (~~ is_zero (Store.acc (walking r) s)) /\ is_zero (Store.acc (walk_ok r) s).
 { destruct Bad as [A|A]; last by right. left. exact (proj2 (invert _ _ false Mis (conj T A))). }
 have Fv := fault_result _ _ _ _ (E _ _ ltac:(do 3 right; by left)) Tw (proj1 Mis)
   (W ltac:(tauto)) ltac:(tauto).
 have [Tx X] := Z.node _ _ _ _ _ _ _ (E _ _ ltac:(do 2 right; by left)) Logic.eq_refl.
 change (Store.acc (exc r) s = C.fit (TE.vtyp (combined r) te) (Store.acc (combined r) s)) in X.
 rewrite (proj1 Fv) (proj2 Fv) in X.
 have Ex : bit (exc r) true by split; [rewrite Tx; exact (proj1 Fv)|exact X].
 exists 1. exact (proj2 (invert _ _ _ (E _ _ ltac:(right; by left)) Ex)).
Qed.
Lemma tree_zero ls fallback :
 (forall v e, List.In (node v e) (tree ls fallback) -> eqn choices phase te s v e) ->
 (forall r, List.In r ls -> TE.vtyp (aligned r) te = Fuint 1) ->
 blocked s ls -> at_zero s (head_id ls fallback).
Proof.
 elim: ls => [|r tl IH] E T H.
 - have [_ V] := Z.node _ _ _ _ _ _ _ (E _ _ ltac:(by left)) Logic.eq_refl.
   exists 1. exact V.
 - apply (lane_zero r (head_id tl fallback)); [|apply T; by left|apply H; by left|].
   + move=> v e M. apply E. apply List.in_or_app. by left.
   + apply IH.
     * move=> v e M. apply E. apply List.in_or_app. by right.
     * move=> a M. apply T. by right.
     * move=> a M. apply H. by right.
Qed.
End LocalFacts.
End MemoryLane.
